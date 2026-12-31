// Independent finite checker. Build and run with
//   g++ -O2 -std=c++17 independent.cpp -lgmpxx -lgmp -o hj19-v2-check
//   ./hj19-v2-check templates.txt certificate
// Words and vectors are indexed from zero, coefficients low degree first.
// '+' requests expansion or a terminal check. It makes no inertia assertion.
#include <exception>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Z = mpz_class;
using Vec = vector<Z>;
using Bits = vector<int>;
using Words = array<Bits,2>;

static void require(bool ok, const string& reason) {
    if (!ok) throw runtime_error(reason);
}

struct Row {
    string a, x, b, y;
    int L;
    vector<int> q;
    int period() const { return int(x.size()); }
};

// First four fields transcribed from HJ.rows. Also pin the v2 L and q
// to make the schedule and the insertion map independent of input edits.
static const Row rows[] = {
    {"1","0100","1","0000",4,{1}},
    {"1","0100","1","0001",4,{1,0,0,0,-1}},
    {"1","01100","1","00000",10,{1,1}},
    {"1","0110","1","0000",12,{1,0,0,1}},
    {"1","011100","1","000000",6,{1,1,1}},
    {"1","0110","1","0011",4,{1,0,0,0,-1}},
    {"1","01100","1","10001",5,{1,0,0,0,0,-1}},
    {"1","011100","1","110001",6,{1,0,0,0,0,0,-1}},
    {"1","10010","1","00000",30,{1,0,0,1}},
    {"110","01","100","00",12,{1,0,-1,0,1}},
    {"110","01","100","01",2,{1,0,-1}},
    {"1","10010","1","00101",5,{1,0,0,0,0,-1}},
    {"1","10","1","00",2,{1}},
    {"1101","10","1001","00",2,{1}},
    {"1","10","1","01",2,{1,0,-1}},
    {"1101","10","1010","10",6,{1,0,-1,1,0,-1}},
    {"1","11010010","1","00000000",24,{1,0,1,1,0,1}},
    {"1","110","1","000",6,{1,1}},
    {"11","100","10","010",6,{1,1,0,-1,-1}},
    {"1","11010010","1","01101001",8,{1,0,0,0,0,0,0,0,-1}},
    {"11","100","11","000",3,{1}},
    {"1","110","1","101",3,{1,0,0,-1}}
};
constexpr int countRows = int(size(rows));
static_assert(countRows == 22);

struct Input {
    ifstream file;
    uint64_t number = 0;
    explicit Input(const char* path) : file(path, ios::binary) {}
    string line() {
        string s;
        ++number;
        require(bool(getline(file,s)) && !file.bad(), "missing line or I/O error");
        if (!file.eof() && !s.empty() && s.back() == '\r') s.pop_back();
        return s;
    }
    void finish() {
        require(file.peek() == char_traits<char>::eof() && file.eof() && !file.bad(),
                "trailing data or I/O error");
    }
    Vec witness(int n) {
        string s = line();
        Vec v(n);
        size_t i = 0;
        auto spaces = [&]() {
            while (i < s.size() && (s[i] == ' ' || s[i] == '\t')) ++i;
        };
        spaces();
        for (Z& z : v) {
            size_t start = i;
            if (i < s.size() && s[i] == '-') ++i;
            size_t first = i;
            while (i < s.size() && '0' <= s[i] && s[i] <= '9') ++i;
            require(i > first && (i == s.size() || s[i] == ' ' || s[i] == '\t'),
                    "missing or malformed decimal integer");
            z = Z(s.substr(start,i-start),10);
            spaces();
        }
        require(i == s.size(), "excess vector data");
        return v;
    }
};

static int digit(const string& a, const string& x, int i) {
    if (i < 0) return 0;
    if (i < int(a.size())) return a[i]-'0';
    return x[(i-int(a.size())) % int(x.size())]-'0';
}

static Words prefix(const Row& r, int d, int n) {
    Words w;
    auto append = [&](int t, const string& a, const string& x) {
        for (int i = 0; i < n; ++i) {
            int bit = digit(a,x,i) + (d ? digit(a,x,i-d) : 0);
            require(bit == 0 || bit == 1, "nonbinary prediction");
            w[t].push_back(bit);
        }
    };
    append(0,r.a,r.x);
    append(1,r.b,r.y);
    return w;
}

// Check insertion by evaluating the quadratic difference on a basis
// and on all sums of two distinct basis vectors (polarization).
static bool guarded(const Vec& x, int j) {
    return x.at(j)-x.at(j+1)+x.at(j+3)-x.at(j+4) == 0;
}

static Vec insertBlock(const Row& r, const Vec& v) {
    int g = int(r.q.size())-1;
    Vec u(r.L);
    if (g > 0) {
        // u begins with v[8..8+g). Solve for the last term of each window.
        for (int i = 0; i < r.L; ++i) {
            if (i < g) u[i] = v.at(8+i);
            else {
                Z sum = 0;
                for (int h = 0; h < g; ++h) sum += r.q[h]*u[i-g+h];
                u[i] = -r.q[g]*sum; // leading coefficient is a unit
            }
        }
    }
    Vec out = v;
    out.insert(out.begin()+8,u.begin(),u.end());
    return out;
}

static Z energy(const Bits& A, const Vec& v) {
    Z e = 0;
    for (int i = 0; i < int(v.size())-8; ++i) {
        Z t = 0;
        for (int h = 0; h <= 8; ++h) t += A[h]*v[i+h];
        e += t*t;
    }
    return e;
}

static void insertion(int id) {
    const Row& r = rows[id];
    int p = r.period();
    require(p > 0 && int(r.y.size()) == p && 0 < r.L && r.L <= 30 && r.L%p == 0,
            "invalid period or block length");
    require(!r.q.empty() && r.q.size() <= 9 && r.q.front() == 1 &&
            (r.q.back() == 1 || r.q.back() == -1), "invalid recurrence");
    // For h >= initial length + p, the difference vanishes by periodicity.
    auto plain = [p](const string& a, const string& x) {
        require(int(a.size())+p <= 9, "support extends beyond local window");
        Bits A(9);
        for (int h = 0; h <= 8; ++h) A[h] = digit(a,x,h)-digit(a,x,h-p);
        return A;
    };
    Bits A = plain(r.a,r.x), B = plain(r.b,r.y);
    auto test = [&](const Vec& v) {
        Vec w = insertBlock(r,v);
        if (id == 15)
            require(guarded(v,8) && guarded(w,8), "insertion guard failed");
        require(energy(A,v)-energy(B,v) == energy(A,w)-energy(B,w),
                "insertion energy failed");
    };
    vector<Vec> basis;
    for (int j = 0; j < 16; ++j) {
        if (id == 15 && j == 12) continue;
        Vec v(16);
        v[j] = 1;
        if (id == 15) v[12] = v[8]-v[9]+v[11];
        test(v);
        for (const Vec& y : basis) {
            Vec sum(16);
            for (int h = 0; h < 16; ++h) sum[h] = v[h]+y[h];
            test(sum);
        }
        basis.push_back(v);
    }
}

static set<Words> checkRows(Input& table) {
    set<Words> good;
    for (int id = 0; id < countRows; ++id) {
        const Row& r = rows[id];
        string expected = r.a+" "+r.x+" "+r.b+" "+r.y+" "+to_string(r.L)+" ";
        for (int h : r.q) expected += to_string(h)+",";
        expected.pop_back();
        require(table.line() == expected, "table mismatch at row "+to_string(id));
        insertion(id);
        good.insert(prefix(r,0,56));
        if (id < 2)
            for (int d = 1; d < 56; d += 2) good.insert(prefix(r,d,56));
    }
    table.finish();
    require(good.size() == 78, "duplicate length-56 predictions");
    return good;
}

// Solve (1+z^d) out = (1-z^p) raw, using the entire actual prefix.
// For d=0 the left multiplier is 1. Length <= 101 and each coefficient
// accumulates at most that many differences of bits, so int suffices.
static Bits normalize(const Bits& raw, int p, int d) {
    Bits out(raw.size());
    for (int i = 0; i < int(raw.size()); ++i) {
        out[i] = raw[i] - (i >= p ? raw[i-p] : 0);
        if (d && i >= d) out[i] -= out[i-d];
    }
    return out;
}

using Triple = array<Vec,3>;
static Triple transposeLower(const Bits& w, const Triple& x) {
    // (lower(w)^t x)[i] = sum_h w[h] x[i+h].
    int n = int(w.size());
    Triple y = {Vec(n),Vec(n),Vec(n)};
    for (int h = 0; h < n; ++h) {
        if (w[h] == 0) continue;
        for (int j = 0; j < 3; ++j)
            for (int i = 0; i+h < n; ++i)
                y[j][i] += w[h]*x[j][i+h];
    }
    return y;
}

struct Symmetric {
    Z m[3][3]; // upper triangle
    void addGram(const Triple& x, int sign) {
        for (int i = 0; i < 3; ++i)
            for (int j = i; j < 3; ++j) {
                Z sum = 0;
                for (size_t k = 0; k < x[i].size(); ++k)
                    sum += x[i][k]*x[j][k];
                m[i][j] += sign*sum;
            }
    }
    Z det() const {
        const auto& a = m[0];
        const auto& b = m[1];
        const auto& c = m[2];
        return a[0]*(b[1]*c[2]-b[2]*b[2])
             - a[1]*(a[1]*c[2]-b[2]*a[2])
             + a[2]*(a[1]*b[2]-b[1]*a[2]);
    }
    bool psd() const {
        for (int i = 0; i < 3; ++i) {
            if (m[i][i] < 0) return false;
            for (int j = i+1; j < 3; ++j)
                if (m[i][i]*m[j][j] < m[i][j]*m[i][j]) return false;
        }
        return det() >= 0;
    }
};

static void rejection(Input& cert, const Words& w, int id, int d) {
    int n = int(w[0].size());
    Triple x;
    for (Vec& v : x) {
        v = cert.witness(n);
        if (id == 15) require(guarded(v,24), "witness guard failed");
    }
    Symmetric gram;
    gram.addGram(x,1);
    require(gram.det() > 0, "dependent witnesses");

    Symmetric minusH; // X^t (-H) X
    for (int t = 0; t < 2; ++t) {
        Bits coeff = id < 0 ? w[t] : normalize(w[t],rows[id].period(),d);
        minusH.addGram(transposeLower(coeff,x), t == 0 ? -1 : 1);
    }
    require(minusH.psd(), "form is positive in some witness direction");
    // The lead added this stronger input condition of HJ.Witness.rejects.
    for (int i = 0; i < 3; ++i)
        for (int j = i+1; j < 3; ++j)
            require(minusH.m[i][j] == 0, "nonorthogonal witnesses");
}

static bool bad(int n) {
    switch (n%30) {
        case 1: case 7: case 15: case 21: case 25: case 27: return true;
        default: return false;
    }
}

struct Stats {
    uint64_t plus = 0, minus = 0, shortChecks = 0, terminals = 0;
};

struct Tree {
    Input& cert;
    const set<Words>& good;
    Stats& stats;
    int id, k, d; // id=-1 marks the initial tree

    void initialPlus(const Words& w, int n) {
        if (n == 71) {
            Words first = w;
            for (Bits& word : first) word.resize(56);
            require(good.count(first) == 1, "terminal outside G_56");
            ++stats.terminals;
        } else if (n >= 21 && bad(n)) {
            // a[0] = b[0] = 1 by construction. Append a[n] = 1.
            for (int i = 1; i < n; ++i)
                if (w[0][i] != w[1][n-i]) return;
            int alt = n%2 ? -1 : 1;
            for (int i = 0; i < n; ++i)
                alt += (i%2 ? -1 : 1)*w[0][i];
            require(alt <= 0, "positive alternating sum");
            ++stats.shortChecks;
        }
    }

    void withPair(Words& w, int pairCode) {
        w[0].push_back(pairCode/2);
        w[1].push_back(pairCode%2);
        visit(w);
        w[0].pop_back();
        w[1].pop_back();
    }

    void visit(Words& w) {
        int n = int(w[0].size());
        string mark = cert.line();
        if (mark == "-") {
            rejection(cert,w,id,d);
            ++stats.minus;
            return;
        }
        require(mark == "+", "expected a node marker");
        ++stats.plus;
        if (id < 0) {
            initialPlus(w,n);
            if (n == 71) return;
        } else {
            require(n < k+16, "unrejected departure at cutoff");
        }
        for (int code = 0; code < 4; ++code) withPair(w,code);
    }
};

static void checkCertificate(Input& cert, const set<Words>& good) {
    Stats first, rest;
    Words root = {Bits{1},Bits{1}};
    Tree{cert,good,first,-1,0,0}.visit(root);
    int cases = 0, trees = 0;
    for (int id = 0; id < countRows; ++id) {
        for (int k = 56; k < 56+rows[id].L; ++k) {
            for (int d = 0; d <= (id < 2 ? 19 : 0); d += (d ? 2 : 1)) {
                ++cases;
                Words w = prefix(rows[id],d,k+1);
                int predicted = 2*w[0][k]+w[1][k];
                for (Bits& word : w) word.pop_back();
                Tree tree{cert,good,rest,id,k,d};
                for (int code = 0; code < 4; ++code) {
                    if (code == predicted) continue;
                    if (code == 3 && d == 0 && id < 2 && k%2 == 1) continue;
                    ++trees;
                    tree.withPair(w,code);
                }
            }
        }
    }
    require(cases == 242 && trees == 722, "unexpected departure schedule");
    cert.finish();
    cout << "22 rows and insertion identities, " << good.size() << " distinct G_56 prefixes\n"
         << "Initial tree: " << first.plus << " +, " << first.minus << " -, "
         << first.shortChecks << " reversal/sign checks, "
         << first.terminals << " terminals at 71\n"
         << "Departures: " << cases << " cases, " << trees << " trees, "
         << rest.plus << " +, " << rest.minus << " -\n"
         << "Checked " << cert.number << " lines through EOF\n";
}

int main(int argc, char** argv) {
    if (argc != 3) {
        cerr << "Usage: hj19-v2-check templates.txt certificate\n";
        return 2;
    }
    Input table(argv[1]), cert(argv[2]);
    try {
        require(table.file.is_open(), "cannot open table");
        require(cert.file.is_open(), "cannot open certificate");
        auto good = checkRows(table);
        checkCertificate(cert,good);
        return 0;
    } catch (const exception& e) {
        if (cert.number || !cert.file.is_open()) cerr << "Certificate line " << cert.number;
        else cerr << "Table line " << table.number;
        cerr << ": " << e.what() << '\n';
        return 1;
    }
}
