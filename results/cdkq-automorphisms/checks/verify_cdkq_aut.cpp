// verify_cdkq_aut.cpp — Independent C++17 exact 3-path stabilizer & polarity
// verifier for CD(k, q) built directly from the original Lazebnik-Ustimenko
// (LU95 / arXiv:2503.07915) coordinate equations.
//
// Checks the order formula of Erskine's (2017) Conjecture 7.10 (modulus read on k)
// on 17 (k, q) cases with odd q > 3, covering all four residues k mod 4 and both
// prime (q = 5, 7, 11, 13, 17, 19) and prime-power (q = 9) fields, plus 4 small-field
// examples outside the hypotheses (q = 3, 4) with their exact expected counts.
// Since the shifts and scalings act transitively on oriented 3-paths starting at
// a line (for every q), |Aut^+| = fwd * #lines * q * (q-1)^2 and
// |Aut| = (fwd + rev) * #lines * q * (q-1)^2; every case that is a row of
// Erskine's Table 7.1 (thesis p. 105) is compared with the printed order.
//
// Supports `--tamper` (a wrong expected stabilizer count) and `--tamper-table`
// (a wrong Table 7.1 value) to confirm planted corruptions fail with non-zero exit.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>

struct Field {
    int p, e, q;
    std::vector<std::vector<int>> add, sub, mul;

    static Field make_prime(int p_) {
        Field F;
        F.p = p_;
        F.e = 1;
        F.q = p_;
        F.add.assign(p_, std::vector<int>(p_));
        F.sub.assign(p_, std::vector<int>(p_));
        F.mul.assign(p_, std::vector<int>(p_));
        for (int a = 0; a < p_; ++a)
            for (int b = 0; b < p_; ++b) {
                F.add[a][b] = (a + b) % p_;
                F.sub[a][b] = (a - b + p_) % p_;
                F.mul[a][b] = (a * b) % p_;
            }
        return F;
    }

    // F_{p^2} = F_p[t] / (t^2 + c1*t + c0)
    static Field make_quad(int p_, int c0, int c1) {
        Field F;
        F.p = p_;
        F.e = 2;
        F.q = p_ * p_;
        F.add.assign(F.q, std::vector<int>(F.q));
        F.sub.assign(F.q, std::vector<int>(F.q));
        F.mul.assign(F.q, std::vector<int>(F.q));
        for (int a = 0; a < F.q; ++a) {
            int a0 = a % p_, a1 = a / p_;
            for (int b = 0; b < F.q; ++b) {
                int b0 = b % p_, b1 = b / p_;
                int s0 = (a0 + b0) % p_, s1 = (a1 + b1) % p_;
                F.add[a][b] = s0 + s1 * p_;
                int d0 = (a0 - b0 + p_) % p_, d1 = (a1 - b1 + p_) % p_;
                F.sub[a][b] = d0 + d1 * p_;
                // (a0 + a1 t)(b0 + b1 t) = a0 b0 + (a0 b1 + a1 b0) t + a1 b1 (-c0 - c1 t)
                int prod2 = (a1 * b1) % p_;
                int prod0 = (a0 * b0 - prod2 * c0) % p_;
                int prod1 = (a0 * b1 + a1 * b0 - prod2 * c1) % p_;
                if (prod0 < 0) prod0 += p_;
                if (prod1 < 0) prod1 += p_;
                F.mul[a][b] = prod0 + prod1 * p_;
            }
        }
        return F;
    }
};

struct Graph {
    int nP = 0, nL = 0, n = 0;
    std::vector<std::vector<int>> adj;
    int P0 = -1, L0 = -1, P1 = -1, L1 = -1;
};

static uint64_t encode_vec(const std::vector<int>& v, int q) {
    uint64_t h = 0;
    for (int x : v) h = h * static_cast<uint64_t>(q) + static_cast<uint64_t>(x);
    return h;
}

static std::vector<int> neighbor_line(const std::vector<int>& P, int l1, int k, const Field& F) {
    std::vector<int> L(k, 0);
    L[0] = l1;
    if (k >= 2) L[1] = F.sub[F.mul[P[0]][L[0]]][P[1]];
    if (k >= 3) L[2] = F.sub[F.mul[P[0]][L[1]]][P[2]];
    if (k >= 4) L[3] = F.sub[F.mul[L[0]][P[1]]][P[3]];
    for (int i = 4; i < k; ++i) {
        int idx1 = i + 1;  // 1-based coordinate index
        int rhs = (idx1 % 4 == 2 || idx1 % 4 == 3)
                      ? F.mul[P[0]][L[i - 2]]
                      : F.mul[L[0]][P[i - 2]];
        L[i] = F.sub[rhs][P[i]];
    }
    return L;
}

static std::vector<int> neighbor_point(const std::vector<int>& L, int p1, int k, const Field& F) {
    std::vector<int> P(k, 0);
    P[0] = p1;
    if (k >= 2) P[1] = F.sub[F.mul[P[0]][L[0]]][L[1]];
    if (k >= 3) P[2] = F.sub[F.mul[P[0]][L[1]]][L[2]];
    if (k >= 4) P[3] = F.sub[F.mul[L[0]][P[1]]][L[3]];
    for (int i = 4; i < k; ++i) {
        int idx1 = i + 1;
        int rhs = (idx1 % 4 == 2 || idx1 % 4 == 3)
                      ? F.mul[P[0]][L[i - 2]]
                      : F.mul[L[0]][P[i - 2]];
        P[i] = F.sub[rhs][L[i]];
    }
    return P;
}

static Graph build_cdkq(int k, const Field& F) {
    Graph G;
    std::unordered_map<uint64_t, int> p_id, l_id;
    std::vector<std::vector<int>> p_coords, l_coords;
    std::vector<std::vector<int>> p_adj, l_adj;

    std::queue<std::pair<int, int>> q_bfs;  // (side: 0=P, 1=L, id)
    std::vector<int> zero(k, 0);
    uint64_t zkey = encode_vec(zero, F.q);
    p_id[zkey] = 0;
    p_coords.push_back(zero);
    p_adj.emplace_back();
    q_bfs.push({0, 0});

    while (!q_bfs.empty()) {
        auto [side, id] = q_bfs.front();
        q_bfs.pop();
        if (side == 0) {
            const auto& P = p_coords[id];
            p_adj[id].reserve(F.q);
            for (int l1 = 0; l1 < F.q; ++l1) {
                auto L = neighbor_line(P, l1, k, F);
                uint64_t key = encode_vec(L, F.q);
                auto it = l_id.find(key);
                int lid;
                if (it == l_id.end()) {
                    lid = static_cast<int>(l_coords.size());
                    l_id[key] = lid;
                    l_coords.push_back(std::move(L));
                    l_adj.emplace_back();
                    q_bfs.push({1, lid});
                } else {
                    lid = it->second;
                }
                p_adj[id].push_back(lid);
            }
        } else {
            const auto& L = l_coords[id];
            l_adj[id].reserve(F.q);
            for (int p1 = 0; p1 < F.q; ++p1) {
                auto P = neighbor_point(L, p1, k, F);
                uint64_t key = encode_vec(P, F.q);
                auto it = p_id.find(key);
                int pid;
                if (it == p_id.end()) {
                    pid = static_cast<int>(p_coords.size());
                    p_id[key] = pid;
                    p_coords.push_back(std::move(P));
                    p_adj.emplace_back();
                    q_bfs.push({0, pid});
                } else {
                    pid = it->second;
                }
                l_adj[id].push_back(pid);
            }
        }
    }

    G.nP = static_cast<int>(p_coords.size());
    G.nL = static_cast<int>(l_coords.size());
    G.n = G.nP + G.nL;
    G.adj.resize(G.n);
    for (int i = 0; i < G.nP; ++i) {
        G.adj[i].reserve(F.q);
        for (int lid : p_adj[i]) G.adj[i].push_back(G.nP + lid);
        std::sort(G.adj[i].begin(), G.adj[i].end());
    }
    for (int i = 0; i < G.nL; ++i) {
        G.adj[G.nP + i].reserve(F.q);
        for (int pid : l_adj[i]) G.adj[G.nP + i].push_back(pid);
        std::sort(G.adj[G.nP + i].begin(), G.adj[G.nP + i].end());
    }

    std::vector<int> e1(k, 0);
    e1[0] = 1;
    uint64_t e1key = encode_vec(e1, F.q);
    G.P0 = p_id.at(zkey);
    G.L0 = G.nP + l_id.at(zkey);
    G.P1 = p_id.at(e1key);
    G.L1 = G.nP + l_id.at(e1key);
    return G;
}

class AutCounter {
public:
    explicit AutCounter(const Graph& g) : G(g) {}

    long long count(const std::vector<std::pair<int, int>>& seeds) {
        std::vector<int> c_src(G.n, 0), c_dst(G.n, 0);
        for (int i = 0; i < static_cast<int>(seeds.size()); ++i) {
            c_src[seeds[i].first] = i + 1;
            c_dst[seeds[i].second] = i + 1;
        }
        return search(std::move(c_src), std::move(c_dst));
    }

private:
    const Graph& G;

    bool has_edge(int u, int v) const {
        const auto& a = G.adj[u];
        return std::binary_search(a.begin(), a.end(), v);
    }

    int refine_wl_pair(std::vector<int>& c1, std::vector<int>& c2) const {
        int n = G.n;
        std::vector<int> n1(n), n2(n);
        int prev_classes = 0;
        for (int round = 0; round < 40; ++round) {
            std::vector<std::pair<std::vector<int>, int>> sig1(n), sig2(n);
            for (int u = 0; u < n; ++u) {
                std::vector<int> s;
                s.reserve(G.adj[u].size() + 1);
                s.push_back(c1[u]);
                for (int w : G.adj[u]) s.push_back(c1[w]);
                std::sort(s.begin() + 1, s.end());
                sig1[u] = {std::move(s), u};
            }
            for (int v = 0; v < n; ++v) {
                std::vector<int> s;
                s.reserve(G.adj[v].size() + 1);
                s.push_back(c2[v]);
                for (int w : G.adj[v]) s.push_back(c2[w]);
                std::sort(s.begin() + 1, s.end());
                sig2[v] = {std::move(s), v};
            }
            std::sort(sig1.begin(), sig1.end());
            std::sort(sig2.begin(), sig2.end());
            int cid = 0;
            for (int i = 0; i < n; ++i) {
                if (sig1[i].first != sig2[i].first) return -1;
                if (i > 0 && sig1[i].first != sig1[i - 1].first) ++cid;
                n1[sig1[i].second] = cid;
                n2[sig2[i].second] = cid;
            }
            c1.swap(n1);
            c2.swap(n2);
            int classes = cid + 1;
            if (classes == prev_classes || classes == n) return classes;
            prev_classes = classes;
        }
        return prev_classes;
    }

    long long search(std::vector<int> c_src, std::vector<int> c_dst) const {
        int classes = refine_wl_pair(c_src, c_dst);
        if (classes < 0) return 0;
        if (classes == G.n) {
            std::vector<int> dst_of_col(G.n, -1);
            for (int v = 0; v < G.n; ++v) dst_of_col[c_dst[v]] = v;
            std::vector<int> f(G.n);
            for (int u = 0; u < G.n; ++u) f[u] = dst_of_col[c_src[u]];
            // Exact edge-by-edge adjacency verification
            for (int u = 0; u < G.n; ++u) {
                for (int nu : G.adj[u]) {
                    if (!has_edge(f[u], f[nu])) return 0;
                }
            }
            return 1;
        }
        // Individualize a vertex from a smallest non-singleton color class
        std::vector<int> cnt(classes, 0);
        for (int u = 0; u < G.n; ++u) cnt[c_src[u]]++;
        int best_col = -1, best_sz = G.n + 1;
        for (int c = 0; c < classes; ++c) {
            if (cnt[c] > 1 && cnt[c] < best_sz) {
                best_sz = cnt[c];
                best_col = c;
            }
        }
        assert(best_col != -1);
        int branch_u = -1;
        for (int u = 0; u < G.n; ++u) {
            if (c_src[u] == best_col) {
                branch_u = u;
                break;
            }
        }
        long long total = 0;
        for (int v = 0; v < G.n; ++v) {
            if (c_dst[v] != best_col) continue;
            auto next_src = c_src;
            auto next_dst = c_dst;
            next_src[branch_u] = classes;
            next_dst[v] = classes;
            total += search(std::move(next_src), std::move(next_dst));
        }
        return total;
    }
};

struct TestCase {
    int k;
    Field F;
    std::string name;
    bool positive;
    long long table71;   // |Aut| printed in Erskine's Table 7.1, or 0 if not a row
    long long ctrl_nP, ctrl_fwd, ctrl_rev;  // exact expected values for the controls
};

int main(int argc, char** argv) {
    bool tamper = (argc > 1 && std::string(argv[1]) == "--tamper");
    bool tamper_table = (argc > 1 && std::string(argv[1]) == "--tamper-table");

    std::vector<TestCase> cases = {
        {3, Field::make_prime(5), "CD(3,5)", true, 10000, 0, 0, 0},
        {4, Field::make_prime(5), "CD(4,5)", true, 100000, 0, 0, 0},
        {5, Field::make_prime(5), "CD(5,5)", true, 500000, 0, 0, 0},
        {6, Field::make_prime(5), "CD(6,5)", true, 500000, 0, 0, 0},
        {7, Field::make_prime(5), "CD(7,5)", true, 0, 0, 0, 0},  // not in Table 7.1
        {3, Field::make_prime(7), "CD(3,7)", true, 86436, 0, 0, 0},
        {4, Field::make_prime(7), "CD(4,7)", true, 1210104, 0, 0, 0},
        {5, Field::make_prime(7), "CD(5,7)", true, 8470728, 0, 0, 0},
        {6, Field::make_prime(7), "CD(6,7)", true, 8470728, 0, 0, 0},
        {3, Field::make_quad(3, 1, 0), "CD(3,9)", true, 839808, 0, 0, 0},   // t^2 + 1 over F_3
        {4, Field::make_quad(3, 1, 0), "CD(4,9)", true, 15116544, 0, 0, 0},
        {3, Field::make_prime(11), "CD(3,11)", true, 1464100, 0, 0, 0},
        {4, Field::make_prime(11), "CD(4,11)", true, 32210200, 0, 0, 0},
        {3, Field::make_prime(13), "CD(3,13)", true, 4112784, 0, 0, 0},
        {4, Field::make_prime(13), "CD(4,13)", true, 106932384, 0, 0, 0},
        {3, Field::make_prime(17), "CD(3,17)", true, 21381376, 0, 0, 0},
        {3, Field::make_prime(19), "CD(3,19)", true, 42224004, 0, 0, 0},
        // Small fields outside the hypotheses: exact expected counts, and the
        // order formula of the conjecture must fail.
        {3, Field::make_prime(3), "CD(3,3)", false, 1296, 27, 4, 0},
        {7, Field::make_prime(3), "CD(7,3)", false, 34992, 729, 4, 0},
        {3, Field::make_quad(2, 1, 1), "CD(3,4)", false, 18432, 64, 4, 4},  // t^2 + t + 1 over F_2
        {4, Field::make_quad(2, 1, 1), "CD(4,4)", false, 18432, 64, 4, 4},
    };

    for (const auto& tc : cases) {
        Graph G = build_cdkq(tc.k, tc.F);
        AutCounter counter(G);
        long long fwd = counter.count({{G.L1, G.L1}, {G.P0, G.P0}, {G.L0, G.L0}, {G.P1, G.P1}});
        long long rev = counter.count({{G.L1, G.P1}, {G.P0, G.L0}, {G.L0, G.P0}, {G.P1, G.L1}});

        int m = tc.k - (tc.k - 2) / 4;
        long long q = tc.F.q;
        long long expected_nP = 1;
        for (int i = 0; i < m; ++i) expected_nP *= q;
        long long paths = G.nL * q * (q - 1) * (q - 1);  // oriented 3-paths starting at a line
        long long aut_plus = fwd * paths;
        long long aut = (fwd + rev) * paths;
        if (rev != 0 && rev != fwd) {
            std::cerr << "FAIL " << tc.name << ": rev=" << rev << " is neither 0 nor fwd\n";
            return 1;
        }
        long long table = tc.table71;
        if (tamper_table && tc.name == "CD(3,11)") table += 1;  // planted corruption of a Table 7.1 value
        if (table != 0 && aut != table) {
            std::cerr << "FAIL " << tc.name << ": |Aut|=" << aut << " but Erskine Table 7.1 prints "
                      << table << "\n";
            return 1;
        }

        if (tc.positive) {
            long long exp_fwd = tc.F.e;
            long long exp_rev = (tc.k % 4 == 3) ? 0 : tc.F.e;
            if (tamper && tc.name == "CD(4,5)") exp_fwd += 1;  // planted corruption
            if (G.nP != expected_nP || G.nL != expected_nP || fwd != exp_fwd || rev != exp_rev) {
                std::cerr << "FAIL " << tc.name << ": nP=" << G.nP
                          << " (exp " << expected_nP << "), fwd=" << fwd
                          << " (exp " << exp_fwd << "), rev=" << rev
                          << " (exp " << exp_rev << ")\n";
                return 1;
            }
            std::cout << "PASS " << tc.name << ": |V|=" << G.n
                      << " (2*q^" << m << "), stab3_fwd=" << fwd
                      << ", stab3_rev=" << rev << ", |Aut+|=" << aut_plus << ", |Aut|=" << aut
                      << (table ? " (= Erskine Table 7.1)" : " (not a Table 7.1 row)") << "\n";
        } else {
            long long fac = (tc.k % 4 == 3) ? 1 : 2;
            long long formula = fac * tc.F.e * expected_nP * q * (q - 1) * (q - 1);
            if (G.nP != tc.ctrl_nP || G.nL != tc.ctrl_nP || fwd != tc.ctrl_fwd || rev != tc.ctrl_rev) {
                std::cerr << "FAIL control " << tc.name << ": nP=" << G.nP << ", fwd=" << fwd
                          << ", rev=" << rev << " differ from the expected exact values\n";
                return 1;
            }
            if (aut == formula) {
                std::cerr << "FAIL control " << tc.name
                          << ": unexpectedly matched the conjectured order formula!\n";
                return 1;
            }
            std::cout << "PASS control " << tc.name << ": |V|=" << G.n
                      << ", stab3_fwd=" << fwd << ", stab3_rev=" << rev
                      << ", |Aut+|=" << aut_plus << ", |Aut|=" << aut
                      << " (= Erskine Table 7.1; conjectured formula would give " << formula << ")\n";
        }
    }

    std::cout << "ALL C++ EXACT 3-PATH STABILIZER & POLARITY CHECKS PASSED.\n";
    return 0;
}
