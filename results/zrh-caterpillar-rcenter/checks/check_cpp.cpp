// Independent C++17 checker for cert.json.
// Builds every caterpillar graph explicitly, verifies tree + caterpillar
// structure, computes exact r-star counts via direct backtracking (n <= 16)
// and graph-level vertex-deletion forest DP (all n), computes exact alpha(T)
// and mu(T) via general-tree DP, verifies every certificate entry, and
// cross-checks the T_m identity and neighbor bounds for m = 2..20.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using i128 = __int128_t;
using u64 = uint64_t;

static std::string to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + int(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

// Minimal strict JSON parser for cert.json
struct JVal {
    enum Type { NUL, BOOL, INT, STR, ARR, OBJ } type = NUL;
    bool b = false;
    i128 iv = 0;
    std::string sv;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("missing JSON key: " + k);
        return it->second;
    }
};

struct Parser {
    const std::string& s;
    size_t pos = 0;
    void ws() { while (pos < s.size() && std::isspace((unsigned char)s[pos])) ++pos; }
    char peek() { ws(); return pos < s.size() ? s[pos] : '\0'; }
    void expect(char c) {
        ws();
        if (pos >= s.size() || s[pos] != c)
            throw std::runtime_error(std::string("JSON parse error: expected ") + c);
        ++pos;
    }
    std::string parse_str() {
        expect('"');
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') { ++pos; if (pos < s.size()) out.push_back(s[pos++]); }
            else out.push_back(s[pos++]);
        }
        expect('"');
        return out;
    }
    JVal parse() {
        char c = peek();
        if (c == '{') {
            ++pos;
            JVal v; v.type = JVal::OBJ;
            if (peek() == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str();
                expect(':');
                v.obj[k] = parse();
                if (peek() == ',') { ++pos; continue; }
                expect('}');
                return v;
            }
        }
        if (c == '[') {
            ++pos;
            JVal v; v.type = JVal::ARR;
            if (peek() == ']') { ++pos; return v; }
            while (true) {
                v.arr.push_back(parse());
                if (peek() == ',') { ++pos; continue; }
                expect(']');
                return v;
            }
        }
        if (c == '"') {
            JVal v; v.type = JVal::STR; v.sv = parse_str(); return v;
        }
        if (c == 't' && s.compare(pos, 4, "true") == 0) { pos += 4; JVal v; v.type = JVal::BOOL; v.b = true; return v; }
        if (c == 'f' && s.compare(pos, 5, "false") == 0) { pos += 5; JVal v; v.type = JVal::BOOL; v.b = false; return v; }
        if (c == 'n' && s.compare(pos, 4, "null") == 0) { pos += 4; return JVal(); }
        if (c == '-' || std::isdigit((unsigned char)c)) {
            bool neg = false;
            if (c == '-') { neg = true; ++pos; }
            i128 val = 0;
            while (pos < s.size() && std::isdigit((unsigned char)s[pos])) {
                val = val * 10 + (s[pos] - '0');
                ++pos;
            }
            JVal v; v.type = JVal::INT; v.iv = neg ? -val : val; return v;
        }
        throw std::runtime_error("JSON unexpected char");
    }
};

using Poly = std::vector<i128>;

static Poly pmul(const Poly& a, const Poly& b) {
    Poly r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i)
        if (a[i] != 0)
            for (size_t j = 0; j < b.size(); ++j)
                r[i + j] += a[i] * b[j];
    return r;
}

static Poly padd(const Poly& a, const Poly& b) {
    size_t n = std::max(a.size(), b.size());
    Poly r(n, 0);
    for (size_t i = 0; i < a.size(); ++i) r[i] += a[i];
    for (size_t i = 0; i < b.size(); ++i) r[i] += b[i];
    return r;
}

struct Graph {
    int n = 0;
    int k = 0;
    std::vector<int> a;
    std::vector<std::vector<int>> adj;
    std::vector<int> leaf_owner; // -1 for spine, else spine index
};

static Graph build_caterpillar(const std::vector<int>& a) {
    if (a.empty()) throw std::runtime_error("empty leaf vector");
    int k = (int)a.size();
    for (int x : a) if (x < 0) throw std::runtime_error("negative leaf count");
    if (k >= 2 && (a[0] < 1 || a[k - 1] < 1))
        throw std::runtime_error("caterpillar endpoints must have >= 1 leaf");
    int sum_a = 0;
    for (int x : a) sum_a += x;
    Graph g;
    g.k = k;
    g.a = a;
    g.n = k + sum_a;
    g.adj.assign(g.n, {});
    g.leaf_owner.assign(g.n, -1);
    int edges = 0;
    for (int i = 0; i + 1 < k; ++i) {
        g.adj[i].push_back(i + 1);
        g.adj[i + 1].push_back(i);
        ++edges;
    }
    int nxt = k;
    for (int i = 0; i < k; ++i) {
        for (int t = 0; t < a[i]; ++t) {
            g.adj[i].push_back(nxt);
            g.adj[nxt].push_back(i);
            g.leaf_owner[nxt] = i;
            ++nxt;
            ++edges;
        }
    }
    if (edges != g.n - 1) throw std::runtime_error("not a tree");
    // Connectivity check
    std::vector<int> vis(g.n, 0), st = {0};
    vis[0] = 1;
    int seen = 0;
    while (!st.empty()) {
        int u = st.back(); st.pop_back(); ++seen;
        for (int w : g.adj[u]) if (!vis[w]) { vis[w] = 1; st.push_back(w); }
    }
    if (seen != g.n) throw std::runtime_error("graph disconnected");
    // Caterpillar check: deleting leaves leaves degree <= 2
    for (int u = 0; u < g.n; ++u) {
        if ((int)g.adj[u].size() <= 1) continue;
        int nl_deg = 0;
        for (int w : g.adj[u]) if ((int)g.adj[w].size() > 1) ++nl_deg;
        if (nl_deg > 2) throw std::runtime_error("not a caterpillar");
    }
    return g;
}

static Poly star_poly_dp(const Graph& g, int root) {
    std::vector<char> forb(g.n, 0);
    forb[root] = 1;
    for (int w : g.adj[root]) forb[w] = 1;
    std::vector<char> vis(g.n, 0);
    Poly tot = {1};
    for (int s = 0; s < g.n; ++s) {
        if (forb[s] || vis[s]) continue;
        std::vector<int> order, parent(g.n, -1), st = {s};
        vis[s] = 1;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            order.push_back(u);
            for (int w : g.adj[u]) {
                if (!forb[w] && !vis[w]) {
                    vis[w] = 1;
                    parent[w] = u;
                    st.push_back(w);
                }
            }
        }
        std::vector<Poly> dp_in(g.n), dp_out(g.n);
        for (int idx = (int)order.size() - 1; idx >= 0; --idx) {
            int u = order[idx];
            Poly pin = {0, 1}, pout = {1};
            for (int w : g.adj[u]) {
                if (!forb[w] && parent[w] == u) {
                    pin = pmul(pin, dp_out[w]);
                    pout = pmul(pout, padd(dp_in[w], dp_out[w]));
                }
            }
            dp_in[u] = std::move(pin);
            dp_out[u] = std::move(pout);
        }
        tot = pmul(tot, padd(dp_in[s], dp_out[s]));
    }
    Poly res(tot.size() + 1, 0);
    for (size_t i = 0; i < tot.size(); ++i) res[i + 1] = tot[i];
    return res;
}

static std::pair<int, int> alpha_mu_dp(const Graph& g) {
    std::vector<int> order, parent(g.n, -1), st = {0};
    std::vector<char> vis(g.n, 0);
    vis[0] = 1;
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        order.push_back(u);
        for (int w : g.adj[u]) if (!vis[w]) { vis[w] = 1; parent[w] = u; st.push_back(w); }
    }
    const int INF = 1000000000;
    std::vector<int> ain(g.n), aout(g.n);
    // Minimum independent dominating set sizes for the three root states.
    std::vector<int> selected(g.n), dominated_below(g.n), needs_parent(g.n);
    for (int idx = (int)order.size() - 1; idx >= 0; --idx) {
        int u = order[idx];
        std::vector<int> ch;
        for (int w : g.adj[u]) if (parent[w] == u) ch.push_back(w);
        int ai = 1, ao = 0;
        for (int c : ch) { ai += aout[c]; ao += std::max(ain[c], aout[c]); }
        ain[u] = ai; aout[u] = ao;
        if (ch.empty()) {
            selected[u] = 1; dominated_below[u] = INF; needs_parent[u] = 0;
        } else {
            int cin = 1, cundom = 0, s0 = 0, s1 = INF;
            for (int c : ch) {
                cin += std::min(dominated_below[c], needs_parent[c]);
                cundom = std::min(INF, cundom + dominated_below[c]);
                int ns0 = std::min(INF, s0 + dominated_below[c]);
                int ns1 = std::min(std::min(INF, s1 + std::min(selected[c], dominated_below[c])),
                                   std::min(INF, s0 + selected[c]));
                s0 = ns0; s1 = ns1;
            }
            selected[u] = cin; dominated_below[u] = s1; needs_parent[u] = cundom;
        }
    }
    return {std::max(ain[0], aout[0]), std::min(selected[0], dominated_below[0])};
}

static void brute_force_check(const Graph& g, int r, const std::vector<i128>& dp_counts, int exp_alpha, int exp_mu) {
    std::vector<u64> am(g.n, 0);
    for (int u = 0; u < g.n; ++u)
        for (int w : g.adj[u]) am[u] |= (u64(1) << w);
    u64 all_mask = (u64(1) << g.n) - 1;
    std::vector<i128> bf(g.n, 0);
    int alpha = 0, mu = g.n;
    auto rec = [&](auto&& self, int v, u64 cur, u64 forb, int sz) -> void {
        if (v == g.n) {
            if (sz > alpha) alpha = sz;
            if ((cur | forb) == all_mask && sz < mu) mu = sz;
            if (sz == r) {
                u64 m = cur;
                while (m) {
                    int b = __builtin_ctzll(m);
                    bf[b] += 1;
                    m &= m - 1;
                }
            }
            return;
        }
        self(self, v + 1, cur, forb, sz);
        if (!((forb >> v) & 1))
            self(self, v + 1, cur | (u64(1) << v), forb | am[v], sz + 1);
    };
    rec(rec, 0, 0, 0, 0);
    if (alpha != exp_alpha || mu != exp_mu)
        throw std::runtime_error("brute-force alpha/mu mismatch");
    if (bf != dp_counts)
        throw std::runtime_error("brute-force vs DP star counts mismatch");
}

static i128 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i128 res = 1;
    for (int i = 1; i <= k; ++i) res = res * (n - k + i) / i;
    return res;
}

static void verify_entry(const std::string& name, const JVal& e, bool strict_required) {
    std::vector<int> a;
    for (const auto& x : e.at("a").arr) a.push_back((int)x.iv);
    Graph g = build_caterpillar(a);
    int r = (int)e.at("r").iv;
    if (g.k != (int)e.at("k").iv || g.n != (int)e.at("n").iv)
        throw std::runtime_error(name + ": k/n mismatch");

    int Delta = 0;
    for (int v = 0; v < g.n; ++v) Delta = std::max(Delta, (int)g.adj[v].size());
    if (Delta != (int)e.at("Delta").iv)
        throw std::runtime_error(name + ": Delta mismatch");

    const auto& sd = e.at("spine_degrees").arr;
    if ((int)sd.size() != g.k) throw std::runtime_error(name + ": spine_degrees len");
    for (int i = 0; i < g.k; ++i)
        if ((int)g.adj[i].size() != (int)sd[i].iv)
            throw std::runtime_error(name + ": spine_degrees mismatch at " + std::to_string(i));

    auto [alpha, mu] = alpha_mu_dp(g);
    if (alpha != (int)e.at("alpha").iv || mu != (int)e.at("mu").iv)
        throw std::runtime_error(name + ": alpha/mu mismatch");
    if ((2 * r <= mu) != e.at("in_ht_range").b)
        throw std::runtime_error(name + ": in_ht_range mismatch");

    std::vector<i128> counts(g.n, 0);
    for (int v = 0; v < g.n; ++v) {
        Poly p = star_poly_dp(g, v);
        counts[v] = (r >= 0 && r < (int)p.size()) ? p[r] : 0;
    }
    if (g.n <= 16) brute_force_check(g, r, counts, alpha, mu);

    const auto& sp_map = e.at("spine_star_sizes").obj;
    const auto& lf_map = e.at("leaf_star_sizes").obj;
    for (int i = 0; i < g.k; ++i) {
        auto it = sp_map.find(std::to_string(i));
        if (it == sp_map.end() || it->second.iv != counts[i])
            throw std::runtime_error(name + ": spine star mismatch at " + std::to_string(i));
    }
    for (int v = 0; v < g.n; ++v) {
        if (g.leaf_owner[v] >= 0) {
            auto it = lf_map.find(std::to_string(g.leaf_owner[v]));
            if (it == lf_map.end() || it->second.iv != counts[v])
                throw std::runtime_error(name + ": leaf star mismatch at owner " + std::to_string(g.leaf_owner[v]));
        }
    }

    i128 max_star = 0;
    for (i128 c : counts) if (c > max_star) max_star = c;
    if (max_star != e.at("max_star_size").iv)
        throw std::runtime_error(name + ": max_star_size mismatch");

    std::vector<char> in_Delta_closed(g.n, 0);
    for (int v = 0; v < g.n; ++v) {
        if ((int)g.adj[v].size() == Delta) {
            in_Delta_closed[v] = 1;
            for (int w : g.adj[v]) in_Delta_closed[w] = 1;
        }
    }
    i128 max_Delta_closed = 0;
    for (int v = 0; v < g.n; ++v)
        if (in_Delta_closed[v] && counts[v] > max_Delta_closed) max_Delta_closed = counts[v];
    if (max_Delta_closed != e.at("max_star_at_Delta_closed_nbr").iv)
        throw std::runtime_error(name + ": max_star_at_Delta_closed_nbr mismatch");

    int max_a = *std::max_element(a.begin(), a.end());
    i128 max_A_leaf = 0;
    for (int v = 0; v < g.n; ++v)
        if (g.leaf_owner[v] >= 0 && a[g.leaf_owner[v]] == max_a && counts[v] > max_A_leaf)
            max_A_leaf = counts[v];
    if (max_A_leaf != e.at("max_star_at_max_leaves_leaf").iv)
        throw std::runtime_error(name + ": max_star_at_max_leaves_leaf mismatch");

    if ((max_star > max_Delta_closed) != e.at("refutes_existential_degree").b)
        throw std::runtime_error(name + ": refutes_existential_degree flag mismatch");
    if ((max_star > max_A_leaf) != e.at("refutes_existential_leaves").b)
        throw std::runtime_error(name + ": refutes_existential_leaves flag mismatch");

    if (strict_required) {
        if (!(max_star > max_Delta_closed))
            throw std::runtime_error(name + ": failed strict inequality " + to_str(max_star) + " <= " + to_str(max_Delta_closed));
        for (int v = 0; v < g.n; ++v) {
            if (counts[v] == max_star) {
                if (g.leaf_owner[v] < 0) throw std::runtime_error(name + ": non-leaf max center");
                if ((int)g.adj[g.leaf_owner[v]].size() >= Delta)
                    throw std::runtime_error(name + ": max center adjacent to Delta vertex");
            }
        }
    }
}

static void check_Tm_family(int m_max) {
    for (int m = 2; m <= m_max; ++m) {
        Graph g = build_caterpillar({m, 0, m - 1, m, m});
        auto [alpha, mu] = alpha_mu_dp(g);
        if (mu != m + 3) throw std::runtime_error("T_m mu mismatch");
        int l0 = -1, l3 = -1;
        for (int v = 0; v < g.n; ++v) {
            if (g.leaf_owner[v] == 0 && l0 < 0) l0 = v;
            if (g.leaf_owner[v] == 3 && l3 < 0) l3 = v;
        }
        Poly P0 = star_poly_dp(g, l0);
        Poly P3 = star_poly_dp(g, l3);
        Poly Pv2 = star_poly_dp(g, 2);
        Poly Pv3 = star_poly_dp(g, 3);
        Poly Pv4 = star_poly_dp(g, 4);
        for (int r = 5; r <= 3 * m + 1; ++r) {
            i128 c0 = r < (int)P0.size() ? P0[r] : 0;
            i128 c3 = r < (int)P3.size() ? P3[r] : 0;
            int j = r - 3;
            i128 f = binom(3 * m - 2, j) - binom(2 * m - 1, j) - binom(2 * m - 2, j) - binom(m - 1, j - 1);
            if (c0 - c3 != f || f <= 0)
                throw std::runtime_error("T_m identity/positivity failed at m=" + std::to_string(m) + " r=" + std::to_string(r));
            for (const Poly* P : {&Pv2, &Pv3, &Pv4}) {
                i128 cu = r < (int)P->size() ? (*P)[r] : 0;
                if (cu > c3) throw std::runtime_error("T_m spine bound failed");
            }
        }
    }
}

int main(int argc, char** argv) {
    try {
        std::string path = (argc > 1) ? argv[1] : "cert.json";
        std::ifstream in(path);
        if (!in) throw std::runtime_error("cannot open " + path);
        std::ostringstream ss;
        ss << in.rdbuf();
        std::string text = ss.str();
        Parser p{text, 0};
        JVal root = p.parse();

        int n_strict = 0, n_tie = 0;
        for (const auto& [name, val] : root.at("strict_counterexamples").obj) {
            verify_entry(name, val, true);
            ++n_strict;
        }
        for (const auto& [name, val] : root.at("universal_tie_examples").obj) {
            verify_entry(name, val, false);
            ++n_tie;
        }
        check_Tm_family(20);
        std::cout << "PASS check_cpp: verified " << n_strict << " strict counterexamples, "
                  << n_tie << " universal-tie witnesses, and T_m (m=2..20).\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "FAIL check_cpp: " << ex.what() << "\n";
        return 1;
    }
}
