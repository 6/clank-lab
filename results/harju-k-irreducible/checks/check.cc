// Read the two certificates in canonical order. No search headers.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Images = vector<string>;

void need(bool ok, const char* why) {
    if (!ok) {
        cerr << why << '\n';
        exit(1);
    }
}

bool free_word(const string& w) {
    for (size_t start = 0; start < w.size(); ++start)
        for (size_t width = 1; start + width*2 <= w.size(); ++width)
            if (w.compare(start, width, w, start+width, width) == 0)
                return false;
    return true;
}

bool blocked(const string& w, int k) {
    for (int end = int(w.size())-1; end > k; --end)
        if (free_word(string(w).erase(end-k, k))) return false;
    return true;
}

void morphism(const Images& f) {
    // Empty image of the empty list is square-free.
    for (size_t a = 0; a < f.size(); ++a) {
        need(f[a].find_first_not_of("012") == string::npos, "alphabet");
        need(free_word(f[a]), "square");
        for (size_t b = 0; b < f.size(); ++b) if (b != a) {
            need(f[b].find(f[a]) == string::npos, "factor");
            need(free_word(f[a]+f[b]), "square");
            for (size_t c = 0; c < f.size(); ++c) if (c != b)
                need(free_word(f[a]+f[b]+f[c]), "square");
        }
    }
}

bool absent(int k, int n) {
    switch (k) {
    case 1: return n == 12 || n == 7 || n == 5 || n == 4;
    case 2: return n == 6;
    case 4: return n == 9 || n == 8;
    default: return false;
    }
}

// A square in a prefix survives every extension. No symmetry reduction.
int exclude(int k, int n, const string& w) {
    if (!free_word(w)) return 0;
    if (int(w.size()) == n) {
        need(!blocked(w, k), "unexpected witness");
        return 1;
    }
    int sum = 0;
    for (char ch = '0'; ch <= '2'; ++ch) sum += exclude(k, n, w+ch);
    return sum;
}

struct Base { int k; Images f; };
int main(int argc, char** argv) {
    need(argc == 3, "arguments");
    ifstream in(argv[1]), routes(argv[2]);
    int len[47] = {};
    vector<Base> bases;
    int tail = 0;
    string line;
    while (getline(in, line)) {
        istringstream src(line);
        string tag;
        int k;
        need(bool(src >> tag >> k), "header");
        bool base = tag == "base";
        Images f(base ? 3 : 7);
        for (auto& w : f) need(bool(src >> w), "code");
        need((src >> ws).eof(), "extra code");
        if (base) {
            need(1 <= k && k <= 46 && !tail, "k");
            int& L = len[k];
            if (!L) L = int(f[0].size());
            need(k < L && L <= max(34, k+1), "length");
            for (auto& w : f) need(int(w.size()) == L, "uniform");
            morphism(f);
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j) if (j != i)
                    need(blocked(f[i]+f[j], k), "deletion");
            bases.push_back({k, f});
        } else {
            need(tag == "tail" && k == tail && tail < 24, "index");
            for (int i = 0; i < 7; ++i)
                need(int(f[i].size()) == (i == 3 ? 24+k : 24), "spacer");
            morphism(f);
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b) if (a != b)
                    need(blocked(f[a]+f[b], 23), "shift"); // exactly columns 1..24
            ++tail;
        }
    }
    need(in.eof() && tail == 24, "tails");

    int trims = 0, words = 0;
    vector<int> leaves;
    for (int pass = 0; pass < 2; ++pass) for (int k = 1; k <= 46; ++k) {
        int L = len[k];
        need(L != 0, "base");
        for (int d = pass ? k+2 : 0; d <= (pass ? 2*L : L-1); ++d) {
            if (pass && absent(k,d)) {
                leaves.push_back(exclude(k,d,""));
                continue;
            }
            const char* why = pass ? "lengths" : "residues";
            need(bool(getline(routes, line)), why);
            istringstream src(line);
            string tag;
            int s, t, row, p, q;
            need(bool(src >> tag >> s >> t >> row >> p >> q), why);
            need(tag == (pass ? "word" : "trim") && s == k && t == d, why);
            need(row >= 0 && size_t(row) < bases.size() && bases[row].k == k, "row");
            const auto& f = bases[row].f;
            if (!pass) {
                need(1 <= p && p <= L && 1 <= q && q <= L && (p+q)%L == d, "trim");
                for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) if (a != b) {
                    need(blocked(f[a].substr(L-p)+f[b], k), "deletion");
                    need(blocked(f[a]+f[b].substr(0,q), k), "deletion");
                }
                ++trims;
            } else {
                int offset;
                need(bool(src >> offset) && offset >= 0 && offset <= 3*L-d, "offset");
                need(0 <= p && p < 3 && 0 <= q && q < 3 && p != q, "letters");
                auto w = (f[p]+f[q]+f[p]).substr(offset,d);
                need(free_word(w) && blocked(w,k), "short");
                ++words;
            }
            need((src >> ws).eof(), "extra field");
        }
    }
    need(!getline(routes,line) && routes.eof(), "extra route");
    cout << "base=" << bases.size() << " residues=" << trims << " short=" << words
         << " rows=" << tail << " missing=" << leaves.size() << " leaves=";
    for (size_t i = 0; i < leaves.size(); ++i) cout << (i ? "," : "") << leaves[i];
    cout << '\n';
}
