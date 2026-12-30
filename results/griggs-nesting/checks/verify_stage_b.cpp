// Constructive verifier for the coupled integral-flow theorems:
//   - Theorem 1 (Rank-3 Multiple-in-Interval F_q Theorem: r1 <= q*r0 <= r2)
//   - Theorem 2 (Rank-3 N_{012} Balanced Star-Partition Theorem, incl. r2 >= (k+1)(r0-1))
//   - Theorem 3 (Higher-Rank F_q Theorems 3(a), 3(b), 3(c) on Rank 4 and Rank 5)
// Every constructed chain decomposition across all 9,000 posets is passed to the
// single general-rank independent validator `validate_nesting`, which checks
// cover-edge membership, vertex-disjointness, full coverage of every level,
// and nested rank sets. Isolated negative controls exercise the same validator
// on collision, non-edge, and non-nested mutations.

#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev, cap; };
    int n; vector<vector<Edge>> g; vector<int> level, ptr;
    Dinic(int n) : n(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, int cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q; level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    int dfs(int u, int t, int pushed) {
        if (!pushed || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (level[e.to] == level[u] + 1 && e.cap > 0) {
                int tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    int max_flow(int s, int t) {
        int flow = 0;
        while (bfs(s, t)) { fill(ptr.begin(), ptr.end(), 0); while (int p = dfs(s, t, 1e9)) flow += p; }
        return flow;
    }
};

// Independent general-rank nesting validator used by ALL 9,000 positive runs
// and by the isolated --corrupt-* negative controls.
static bool validate_nesting(
    const vector<int>& r,
    const vector<vector<pair<int,int>>>& adj,
    const vector<vector<pair<int,int>>>& chains,
    string* reason_out = nullptr)
{
    auto fail = [&](const string& msg) {
        if (reason_out) *reason_out = msg;
        return false;
    };
    int num_levels = (int)r.size();
    if (num_levels < 2 || num_levels > 60 || (int)adj.size() != num_levels - 1)
        return fail("BAD_SPEC");
    vector<set<pair<int,int>>> edge_sets(num_levels - 1);
    for (int l = 0; l < num_levels - 1; ++l) {
        for (auto [u, v] : adj[l]) edge_sets[l].insert({u, v});
    }
    vector<vector<int>> used(num_levels);
    for (int l = 0; l < num_levels; ++l) used[l].assign(r[l], 0);

    vector<uint64_t> masks;
    vector<int> lengths;
    masks.reserve(chains.size());
    lengths.reserve(chains.size());

    for (const auto& ch : chains) {
        if (ch.empty()) return fail("EMPTY_CHAIN");
        uint64_t mask = 0;
        for (size_t k = 0; k < ch.size(); ++k) {
            int l = ch[k].first, v = ch[k].second;
            if (l < 0 || l >= num_levels || v < 0 || v >= r[l]) return fail("OUT_OF_BOUNDS");
            if (k > 0) {
                int pl = ch[k - 1].first, pv = ch[k - 1].second;
                if (l != pl + 1 || !edge_sets[pl].count({pv, v})) return fail("NON_EDGE");
            }
            if (used[l][v]++ != 0) return fail("COLLISION");
            mask |= (uint64_t(1) << l);
        }
        masks.push_back(mask);
        lengths.push_back((int)ch.size());
    }
    for (int l = 0; l < num_levels; ++l) {
        for (int v = 0; v < r[l]; ++v) {
            if (used[l][v] != 1) return fail("UNCOVERED");
        }
    }
    for (size_t i = 0; i < chains.size(); ++i) {
        for (size_t j = 0; j < chains.size(); ++j) {
            if (lengths[i] <= lengths[j] && (masks[i] & ~masks[j]) != 0)
                return fail("NOT_NESTED");
        }
    }
    if (reason_out) *reason_out = "OK";
    return true;
}

static void require_valid(const char* label,
                          const vector<int>& r,
                          const vector<vector<pair<int,int>>>& adj,
                          const vector<vector<pair<int,int>>>& chains) {
    string reason;
    if (!validate_nesting(r, adj, chains, &reason)) {
        fprintf(stderr, "FAIL [%s]: validate_nesting rejected output (%s)\n", label, reason.c_str());
        exit(1);
    }
}

// Random minimal positive-flow NMP forest via NW-corner on permuted vertices
static vector<pair<int,int>> rand_nmp_forest(int A, int B, mt19937 &rng) {
    vector<int> pA(A), pB(B);
    iota(pA.begin(), pA.end(), 0); iota(pB.begin(), pB.end(), 0);
    shuffle(pA.begin(), pA.end(), rng); shuffle(pB.begin(), pB.end(), rng);
    vector<pair<int,int>> edges;
    int i = 0, j = 0; long long remA = B, remB = A;
    while (i < A && j < B) {
        edges.push_back({pA[i], pB[j]});
        if (remA < remB) { remB -= remA; i++; remA = B; }
        else if (remB < remA) { remA -= remB; j++; remB = A; }
        else { i++; j++; remA = B; remB = A; }
    }
    return edges;
}

// Verify Theorem 1 (Rank-3 F_q Theorem) on random & adversarial CSP posets
static void test_theorem_1(int r0, int r1, int r2, int trials, mt19937 &rng) {
    int q = r2 / r0, qr0 = q * r0;
    assert(qr0 >= r1 && qr0 <= r2);
    int D = (qr0 + r1 - 1) / r1;
    assert(D >= 1 && D <= q);
    for (int tr = 0; tr < trials; tr++) {
        vector<pair<int,int>> e01, e12, e23;
        if (tr % 3 == 0 && r0 % 2 == 0 && r1 % (r0 / 2) == 0 && r2 % r0 == 0) {
            int m = r0 / 2, len = r1 / m, dstar = r2 / r0;
            vector<int> pu(r1), pv(r2);
            iota(pu.begin(), pu.end(), 0); iota(pv.begin(), pv.end(), 0);
            shuffle(pu.begin(), pu.end(), rng); shuffle(pv.begin(), pv.end(), rng);
            for (int i = 0; i < m; i++)
                for (int t = 0; t < len; t++) { e01.push_back({2*i, pu[i*len+t]}); e01.push_back({2*i+1, pu[i*len+t]}); }
            for (int j = 0; j < r0; j++)
                for (int t = 0; t < dstar; t++) e23.push_back({pv[j*dstar+t], j});
            e12 = rand_nmp_forest(r1, r2, rng);
        } else {
            e01 = rand_nmp_forest(r0, r1, rng);
            e12 = rand_nmp_forest(r1, r2, rng);
            e23 = rand_nmp_forest(r2, r0, rng);
        }
        int S = 0, o0 = 1, o1i = o0 + r0, o1o = o1i + r1, o2i = o1o + r1, o2o = o2i + r2, o3 = o2o + r2, T = o3 + r0;
        int SS = T + 1, TT = T + 2;
        Dinic fl(TT + 1); vector<int> bal(TT + 1, 0);
        auto add_lb = [&](int u, int v, int lo, int hi) {
            if (hi > lo) fl.add_edge(u, v, hi - lo);
            bal[u] -= lo; bal[v] += lo;
        };
        for (int x = 0; x < r0; x++) add_lb(S, o0 + x, q, q);
        for (auto [x, u] : e01) add_lb(o0 + x, o1i + u, 0, D);
        for (int u = 0; u < r1; u++) add_lb(o1i + u, o1o + u, 1, D);
        for (auto [u, v] : e12) add_lb(o1o + u, o2i + v, 0, 1);
        for (int v = 0; v < r2; v++) add_lb(o2i + v, o2o + v, 0, 1);
        for (auto [v, y] : e23) add_lb(o2o + v, o3 + y, 0, 1);
        for (int y = 0; y < r0; y++) add_lb(o3 + y, T, q, q);
        add_lb(T, S, qr0, qr0);
        int need = 0;
        for (int i = 0; i <= T; i++) {
            if (bal[i] > 0) { fl.add_edge(SS, i, bal[i]); need += bal[i]; }
            else if (bal[i] < 0) fl.add_edge(i, TT, -bal[i]);
        }
        assert(fl.max_flow(SS, TT) == need);

        vector<vector<int>> stars(r1);
        vector<int> y_of_v(r2, -1);
        for (int v = 0; v < r2; v++)
            for (auto &e : fl.g[o2o + v]) if (e.to >= o3 && e.to < o3 + r0 && e.cap == 0) { y_of_v[v] = e.to - o3; break; }
        for (int u = 0; u < r1; u++) {
            for (auto &e : fl.g[o1o + u]) if (e.to >= o2i && e.to < o2i + r2 && e.cap == 0) stars[u].push_back(e.to - o2i);
            assert((int)stars[u].size() >= 1 && (int)stars[u].size() <= D);
        }

        int HS = 0, h0 = 1, h1i = h0 + r0, h1o = h1i + r1, h3 = h1o + r1, HT = h3 + r0;
        Dinic hd(HT + 1);
        for (int x = 0; x < r0; x++) hd.add_edge(HS, h0 + x, 1);
        for (int x = 0; x < r0; x++)
            for (auto &e : fl.g[o0 + x]) if (e.to >= o1i && e.to < o1i + r1 && D - e.cap > 0)
                hd.add_edge(h0 + x, h1i + (e.to - o1i), 1);
        for (int u = 0; u < r1; u++) {
            hd.add_edge(h1i + u, h1o + u, 1);
            set<int> ys; for (int v : stars[u]) ys.insert(y_of_v[v]);
            for (int y : ys) hd.add_edge(h1o + u, h3 + y, 1);
        }
        for (int y = 0; y < r0; y++) hd.add_edge(h3 + y, HT, 1);
        assert(hd.max_flow(HS, HT) == r0);

        vector<int> x2u(r0, -1), u2y(r1, -1);
        for (int x = 0; x < r0; x++)
            for (auto &e : hd.g[h0 + x]) if (e.to >= h1i && e.to < h1i + r1 && e.cap == 0) x2u[x] = e.to - h1i;
        for (int u = 0; u < r1; u++)
            for (auto &e : hd.g[h1o + u]) if (e.to >= h3 && e.to < h3 + r0 && e.cap == 0) u2y[u] = e.to - h3;

        vector<vector<pair<int,int>>> chains;
        vector<bool> usedU(r1, false), usedV(r2, false);
        for (int x = 0; x < r0; x++) {
            int u = x2u[x], y = u2y[u], cv = -1;
            for (int v : stars[u]) if (y_of_v[v] == y) { cv = v; break; }
            usedU[u] = true; usedV[cv] = true;
            chains.push_back({{0, x}, {1, u}, {2, cv}, {3, y}});
        }
        for (int u = 0; u < r1; u++) if (!usedU[u]) {
            int v = stars[u][0];
            usedU[u] = true; usedV[v] = true;
            chains.push_back({{1, u}, {2, v}});
        }
        for (int v = 0; v < r2; v++) if (!usedV[v]) chains.push_back({{2, v}});
        require_valid("Theorem 1", {r0, r1, r2, r0}, {e01, e12, e23}, chains);
    }
}

// Verify Theorem 2 (Rank-3 N_{012} Star-Partition Theorem)
static void test_theorem_2(int r0, int r1, int r2, int trials, mt19937 &rng) {
    int d = r2 / r1, q = r2 / r0;
    for (int tr = 0; tr < trials; tr++) {
        auto e01 = rand_nmp_forest(r0, r1, rng);
        auto e12 = rand_nmp_forest(r1, r2, rng);
        auto e23 = rand_nmp_forest(r2, r0, rng);
        int S = 0, o0 = 1, o1i = o0 + r0, o1o = o1i + r1, o2 = o1o + r1, T = o2 + r2;
        int SS = T + 1, TT = T + 2;
        Dinic fl(TT + 1); vector<int> bal(TT + 1, 0);
        auto add_lb = [&](int u, int v, int lo, int hi) {
            if (hi > lo) fl.add_edge(u, v, hi - lo);
            bal[u] -= lo; bal[v] += lo;
        };
        for (int x = 0; x < r0; x++) add_lb(S, o0 + x, q, q + 1);
        for (auto [x, u] : e01) add_lb(o0 + x, o1i + u, 0, r2);
        for (int u = 0; u < r1; u++) add_lb(o1i + u, o1o + u, d, d + 1);
        for (auto [u, v] : e12) add_lb(o1o + u, o2 + v, 0, 1);
        for (int v = 0; v < r2; v++) add_lb(o2 + v, T, 1, 1);
        add_lb(T, S, r2, r2);
        int need = 0;
        for (int i = 0; i <= T; i++) {
            if (bal[i] > 0) { fl.add_edge(SS, i, bal[i]); need += bal[i]; }
            else if (bal[i] < 0) fl.add_edge(i, TT, -bal[i]);
        }
        assert(fl.max_flow(SS, TT) == need);
        vector<int> owner(r2, -1);
        vector<vector<int>> stars(r1);
        for (int u = 0; u < r1; u++)
            for (auto &e : fl.g[o1o + u]) if (e.to >= o2 && e.to < o2 + r2 && e.cap == 0) {
                owner[e.to - o2] = u; stars[u].push_back(e.to - o2);
            }
        int NS = 0, n0 = 1, n1i = n0 + r0, n1o = n1i + r1, n3 = n1o + r1, NT = n3 + r0;
        Dinic md(NT + 1);
        for (int x = 0; x < r0; x++) md.add_edge(NS, n0 + x, 1);
        for (auto [x, u] : e01) md.add_edge(n0 + x, n1i + u, 1);
        for (int u = 0; u < r1; u++) md.add_edge(n1i + u, n1o + u, 1);
        vector<vector<bool>> hasK(r1, vector<bool>(r0, false));
        for (auto [v, y] : e23) {
            int u = owner[v];
            if (!hasK[u][y]) { hasK[u][y] = true; md.add_edge(n1o + u, n3 + y, 1); }
        }
        for (int y = 0; y < r0; y++) md.add_edge(n3 + y, NT, 1);
        assert(md.max_flow(NS, NT) == r0);

        set<pair<int,int>> s23(e23.begin(), e23.end());
        vector<int> x2u(r0, -1), u2y(r1, -1);
        for (int x = 0; x < r0; x++)
            for (auto &e : md.g[n0 + x]) if (e.to >= n1i && e.to < n1i + r1 && e.cap == 0) x2u[x] = e.to - n1i;
        for (int u = 0; u < r1; u++)
            for (auto &e : md.g[n1o + u]) if (e.to >= n3 && e.to < n3 + r0 && e.cap == 0) u2y[u] = e.to - n3;

        vector<vector<pair<int,int>>> chains;
        vector<bool> usedU(r1, false), usedV(r2, false);
        for (int x = 0; x < r0; x++) {
            int u = x2u[x], y = u2y[u], cv = -1;
            for (int v : stars[u]) if (s23.count({v, y})) { cv = v; break; }
            usedU[u] = true; usedV[cv] = true;
            chains.push_back({{0, x}, {1, u}, {2, cv}, {3, y}});
        }
        for (int u = 0; u < r1; u++) if (!usedU[u]) {
            int v = stars[u][0];
            usedU[u] = true; usedV[v] = true;
            chains.push_back({{1, u}, {2, v}});
        }
        for (int v = 0; v < r2; v++) if (!usedV[v]) chains.push_back({{2, v}});
        require_valid("Theorem 2", {r0, r1, r2, r0}, {e01, e12, e23}, chains);
    }
}

// Verify Theorem 3(b) (Rank 4 peak-at-2: r0 | r3) and 3(c) (Rank 4 peak-at-3: r0 | r2)
static void test_theorem_5bc_rank4(bool peak3, int r0, int r1, int r2, int r3, int trials, mt19937 &rng) {
    int r_div = peak3 ? r2 : r3;
    int r_peak = peak3 ? r3 : r2;
    assert(r_div % r0 == 0 && r0 < r1 && r1 <= r_div && r_div < r_peak);
    int q = r_div / r0, D1 = (r_div + r1 - 1) / r1;
    assert(D1 <= q);
    for (int tr = 0; tr < trials; tr++) {
        auto e01 = rand_nmp_forest(r0, r1, rng);
        auto e12 = rand_nmp_forest(r1, r2, rng);
        auto e23 = rand_nmp_forest(r2, r3, rng);
        auto e34 = rand_nmp_forest(r3, r0, rng);
        int S = 0, o0 = 1, o1i = o0 + r0, o1o = o1i + r1, o2i = o1o + r1, o2o = o2i + r2;
        int o3i = o2o + r2, o3o = o3i + r3, o4 = o3o + r3, T = o4 + r0;
        int SS = T + 1, TT = T + 2;
        Dinic fl(TT + 1); vector<int> bal(TT + 1, 0);
        auto add_lb = [&](int u, int v, int lo, int hi) {
            if (hi > lo) fl.add_edge(u, v, hi - lo);
            bal[u] -= lo; bal[v] += lo;
        };
        for (int x = 0; x < r0; x++) add_lb(S, o0 + x, q, q);
        for (auto [x, u] : e01) add_lb(o0 + x, o1i + u, 0, D1);
        for (int u = 0; u < r1; u++) add_lb(o1i + u, o1o + u, 1, D1);
        for (auto [u, v] : e12) add_lb(o1o + u, o2i + v, 0, 1);
        for (int v = 0; v < r2; v++) add_lb(o2i + v, o2o + v, peak3 ? 1 : 0, 1);
        for (auto [v, w] : e23) add_lb(o2o + v, o3i + w, 0, 1);
        for (int w = 0; w < r3; w++) add_lb(o3i + w, o3o + w, peak3 ? 0 : 1, 1);
        for (auto [w, y] : e34) add_lb(o3o + w, o4 + y, 0, 1);
        for (int y = 0; y < r0; y++) add_lb(o4 + y, T, q, q);
        add_lb(T, S, r_div, r_div);
        int need = 0;
        for (int i = 0; i <= T; i++) {
            if (bal[i] > 0) { fl.add_edge(SS, i, bal[i]); need += bal[i]; }
            else if (bal[i] < 0) fl.add_edge(i, TT, -bal[i]);
        }
        assert(fl.max_flow(SS, TT) == need);

        vector<int> v2w(r2, -1), w2y(r3, -1);
        for (int v = 0; v < r2; v++)
            for (auto &e : fl.g[o2o + v]) if (e.to >= o3i && e.to < o3i + r3 && e.cap == 0) v2w[v] = e.to - o3i;
        for (int w = 0; w < r3; w++)
            for (auto &e : fl.g[o3o + w]) if (e.to >= o4 && e.to < o4 + r0 && e.cap == 0) w2y[w] = e.to - o4;
        vector<vector<tuple<int,int,int>>> stars(r1);
        for (int u = 0; u < r1; u++) {
            for (auto &e : fl.g[o1o + u]) if (e.to >= o2i && e.to < o2i + r2 && e.cap == 0) {
                int v = e.to - o2i, w = v2w[v], y = w2y[w];
                assert(w != -1 && y != -1);
                stars[u].push_back({v, w, y});
            }
            assert((int)stars[u].size() >= 1 && (int)stars[u].size() <= D1);
        }
        int HS = 0, h0 = 1, h1i = h0 + r0, h1o = h1i + r1, h4 = h1o + r1, HT = h4 + r0;
        Dinic hd(HT + 1);
        for (int x = 0; x < r0; x++) hd.add_edge(HS, h0 + x, 1);
        for (int x = 0; x < r0; x++)
            for (auto &e : fl.g[o0 + x]) if (e.to >= o1i && e.to < o1i + r1 && D1 - e.cap > 0)
                hd.add_edge(h0 + x, h1i + (e.to - o1i), 1);
        for (int u = 0; u < r1; u++) {
            hd.add_edge(h1i + u, h1o + u, 1);
            set<int> ys; for (auto [v, w, y] : stars[u]) ys.insert(y);
            for (int y : ys) hd.add_edge(h1o + u, h4 + y, 1);
        }
        for (int y = 0; y < r0; y++) hd.add_edge(h4 + y, HT, 1);
        assert(hd.max_flow(HS, HT) == r0);

        vector<int> x2u(r0, -1), u2y(r1, -1);
        for (int x = 0; x < r0; x++)
            for (auto &e : hd.g[h0 + x]) if (e.to >= h1i && e.to < h1i + r1 && e.cap == 0) x2u[x] = e.to - h1i;
        for (int u = 0; u < r1; u++)
            for (auto &e : hd.g[h1o + u]) if (e.to >= h4 && e.to < h4 + r0 && e.cap == 0) u2y[u] = e.to - h4;

        vector<vector<pair<int,int>>> chains;
        vector<bool> usedU(r1, false), usedV(r2, false), usedW(r3, false);
        for (int x = 0; x < r0; x++) {
            int u = x2u[x], y = u2y[u], ci = -1;
            for (int i = 0; i < (int)stars[u].size(); i++) if (get<2>(stars[u][i]) == y) { ci = i; break; }
            auto [v, w, yy] = stars[u][ci];
            usedU[u] = true; usedV[v] = true; usedW[w] = true;
            chains.push_back({{0, x}, {1, u}, {2, v}, {3, w}, {4, y}});
            for (int i = 0; i < (int)stars[u].size(); i++) if (i != ci) {
                auto [v2, w2, y2] = stars[u][i];
                usedV[v2] = true; usedW[w2] = true;
                chains.push_back({{2, v2}, {3, w2}});
            }
        }
        for (int u = 0; u < r1; u++) if (!usedU[u]) {
            auto [v0, w0, y0] = stars[u][0];
            usedU[u] = true; usedV[v0] = true; usedW[w0] = true;
            chains.push_back({{1, u}, {2, v0}, {3, w0}});
            for (int i = 1; i < (int)stars[u].size(); i++) {
                auto [v2, w2, y2] = stars[u][i];
                usedV[v2] = true; usedW[w2] = true;
                chains.push_back({{2, v2}, {3, w2}});
            }
        }
        if (peak3) {
            for (int w = 0; w < r3; w++) if (!usedW[w]) chains.push_back({{3, w}});
        } else {
            for (int v = 0; v < r2; v++) if (!usedV[v]) chains.push_back({{2, v}});
        }
        require_valid(peak3 ? "Theorem 3(c)" : "Theorem 3(b)", {r0, r1, r2, r3, r0}, {e01, e12, e23, e34}, chains);
    }
}

// Verify Theorem 3(a) on Rank 5 peak-at-4: r1 | r2 | r3 and r3 <= q*r0 <= r4
static void test_theorem_5a_rank5(int r0, int r1, int r2, int r3, int r4, int trials, mt19937 &rng) {
    assert(r2 % r1 == 0 && r3 % r2 == 0 && (r4 / r0) * r0 >= r3);
    int c1 = r2 / r1, c2 = r3 / r2, q = r4 / r0, qr0 = q * r0;
    int D1 = (qr0 + r1 - 1) / r1, D2 = (qr0 + r2 - 1) / r2, D3 = (qr0 + r3 - 1) / r3;
    assert(D1 <= q);
    for (int tr = 0; tr < trials; tr++) {
        auto e01 = rand_nmp_forest(r0, r1, rng);
        auto e12 = rand_nmp_forest(r1, r2, rng);
        auto e23 = rand_nmp_forest(r2, r3, rng);
        auto e34 = rand_nmp_forest(r3, r4, rng);
        auto e45 = rand_nmp_forest(r4, r0, rng);
        auto part = [&](int A, int B, int c, const vector<pair<int,int>> &es) {
            Dinic d(A + B + 2);
            for (int u = 0; u < A; u++) d.add_edge(A + B, u, c);
            for (auto [u, v] : es) d.add_edge(u, A + v, 1);
            for (int v = 0; v < B; v++) d.add_edge(A + v, A + B + 1, 1);
            assert(d.max_flow(A + B, A + B + 1) == B);
            vector<vector<int>> res(A);
            for (int u = 0; u < A; u++)
                for (auto &e : d.g[u]) if (e.to >= A && e.to < A + B && e.cap == 0) res[u].push_back(e.to - A);
            return res;
        };
        auto T1 = part(r1, r2, c1, e12);
        auto T2 = part(r2, r3, c2, e23);

        int S = 0, o0 = 1, o1i = o0 + r0, o1o = o1i + r1, o2i = o1o + r1, o2o = o2i + r2;
        int o3i = o2o + r2, o3o = o3i + r3, o4i = o3o + r3, o4o = o4i + r4, o5 = o4o + r4, T = o5 + r0;
        int SS = T + 1, TT = T + 2;
        Dinic fl(TT + 1); vector<int> bal(TT + 1, 0);
        auto add_lb = [&](int u, int v, int lo, int hi) {
            if (hi > lo) fl.add_edge(u, v, hi - lo);
            bal[u] -= lo; bal[v] += lo;
        };
        for (int x = 0; x < r0; x++) add_lb(S, o0 + x, q, q);
        for (auto [x, u] : e01) add_lb(o0 + x, o1i + u, 0, D1);
        for (int u = 0; u < r1; u++) {
            add_lb(o1i + u, o1o + u, r3 / r1, D1);
            for (int v : T1[u]) add_lb(o1o + u, o2i + v, r3 / r2, D2);
        }
        for (int v = 0; v < r2; v++) {
            add_lb(o2i + v, o2o + v, r3 / r2, D2);
            for (int w : T2[v]) add_lb(o2o + v, o3i + w, 1, D3);
        }
        for (int w = 0; w < r3; w++) add_lb(o3i + w, o3o + w, 1, D3);
        for (auto [w, z] : e34) add_lb(o3o + w, o4i + z, 0, 1);
        for (int z = 0; z < r4; z++) add_lb(o4i + z, o4o + z, 0, 1);
        for (auto [z, y] : e45) add_lb(o4o + z, o5 + y, 0, 1);
        for (int y = 0; y < r0; y++) add_lb(o5 + y, T, q, q);
        add_lb(T, S, qr0, qr0);
        int need = 0;
        for (int i = 0; i <= T; i++) {
            if (bal[i] > 0) { fl.add_edge(SS, i, bal[i]); need += bal[i]; }
            else if (bal[i] < 0) fl.add_edge(i, TT, -bal[i]);
        }
        assert(fl.max_flow(SS, TT) == need);

        vector<int> z2y(r4, -1);
        for (int z = 0; z < r4; z++)
            for (auto &e : fl.g[o4o + z]) if (e.to >= o5 && e.to < o5 + r0 && e.cap == 0) z2y[z] = e.to - o5;
        vector<vector<pair<int,int>>> Sw(r3);
        for (int w = 0; w < r3; w++) {
            for (auto &e : fl.g[o3o + w]) if (e.to >= o4i && e.to < o4i + r4 && e.cap == 0)
                Sw[w].push_back({e.to - o4i, z2y[e.to - o4i]});
            assert(!Sw[w].empty());
        }
        int HS = 0, h0 = 1, h1i = h0 + r0, h1o = h1i + r1, h5 = h1o + r1, HT = h5 + r0;
        Dinic hd(HT + 1);
        for (int x = 0; x < r0; x++) hd.add_edge(HS, h0 + x, 1);
        for (int x = 0; x < r0; x++)
            for (auto &e : fl.g[o0 + x]) if (e.to >= o1i && e.to < o1i + r1 && D1 - e.cap > 0)
                hd.add_edge(h0 + x, h1i + (e.to - o1i), 1);
        for (int u = 0; u < r1; u++) {
            hd.add_edge(h1i + u, h1o + u, 1);
            set<int> ys;
            for (int v : T1[u]) for (int w : T2[v]) for (auto [z, y] : Sw[w]) ys.insert(y);
            for (int y : ys) hd.add_edge(h1o + u, h5 + y, 1);
        }
        for (int y = 0; y < r0; y++) hd.add_edge(h5 + y, HT, 1);
        assert(hd.max_flow(HS, HT) == r0);

        vector<int> x2u(r0, -1), u2y(r1, -1);
        for (int x = 0; x < r0; x++)
            for (auto &e : hd.g[h0 + x]) if (e.to >= h1i && e.to < h1i + r1 && e.cap == 0) x2u[x] = e.to - h1i;
        for (int u = 0; u < r1; u++)
            for (auto &e : hd.g[h1o + u]) if (e.to >= h5 && e.to < h5 + r0 && e.cap == 0) u2y[u] = e.to - h5;

        vector<vector<pair<int,int>>> chains;
        vector<bool> usedU(r1, false), usedV(r2, false), usedW(r3, false), usedZ(r4, false);
        for (int x = 0; x < r0; x++) {
            int u = x2u[x], y = u2y[u];
            int cv = -1, cw = -1, cz = -1;
            for (int v : T1[u]) {
                for (int w : T2[v]) {
                    for (auto [z, yy] : Sw[w]) if (yy == y) { cv = v; cw = w; cz = z; break; }
                    if (cv != -1) break;
                }
                if (cv != -1) break;
            }
            usedU[u] = true; usedV[cv] = true; usedW[cw] = true; usedZ[cz] = true;
            chains.push_back({{0, x}, {1, u}, {2, cv}, {3, cw}, {4, cz}, {5, y}});
        }
        for (int u = 0; u < r1; u++) if (!usedU[u]) {
            int v = T1[u][0], w = T2[v][0], z = Sw[w][0].first;
            usedU[u] = true; usedV[v] = true; usedW[w] = true; usedZ[z] = true;
            chains.push_back({{1, u}, {2, v}, {3, w}, {4, z}});
        }
        for (int v = 0; v < r2; v++) if (!usedV[v]) {
            int w = T2[v][0], z = Sw[w][0].first;
            usedV[v] = true; usedW[w] = true; usedZ[z] = true;
            chains.push_back({{2, v}, {3, w}, {4, z}});
        }
        for (int w = 0; w < r3; w++) if (!usedW[w]) {
            int z = Sw[w][0].first;
            usedW[w] = true; usedZ[z] = true;
            chains.push_back({{3, w}, {4, z}});
        }
        for (int z = 0; z < r4; z++) if (!usedZ[z]) chains.push_back({{4, z}});
        require_valid("Theorem 3(a)", {r0, r1, r2, r3, r4, r0}, {e01, e12, e23, e34, e45}, chains);
    }
}

static int run_isolated_corrupt(const string& mode) {
    // Valid baseline NM(2,3,4,2) instance
    const vector<int> r = {2, 3, 4, 2};
    const vector<pair<int,int>> g01 = {{0,0},{0,1},{1,1},{1,2}};
    const vector<pair<int,int>> g12 = {{0,0},{0,1},{1,1},{1,2},{2,2},{2,3}};
    const vector<pair<int,int>> g23 = {{0,0},{1,0},{2,1},{3,1}};
    const vector<vector<pair<int,int>>> base_chains = {
        {{0,0}, {1,0}, {2,0}, {3,0}},
        {{0,1}, {1,2}, {2,3}, {3,1}},
        {{1,1}, {2,1}},
        {{2,2}}
    };
    string reason;
    if (!validate_nesting(r, {g01, g12, g23}, base_chains, &reason)) {
        fprintf(stderr, "ERROR: valid baseline failed (%s)\n", reason.c_str());
        return 1;
    }

    auto adj = vector<vector<pair<int,int>>>{g01, g12, g23};
    auto chains = base_chains;
    string expected_reason;

    if (mode == "--corrupt-collision") {
        // Keep all edges valid ({0,1} in g01, {1,1} in g12, {1,0} in g23), collide (1,1) and (2,1).
        chains[0] = {{0,0}, {1,1}, {2,1}, {3,0}};
        expected_reason = "COLLISION";
    } else if (mode == "--corrupt-nonedge") {
        // Keep the EXACT valid baseline chains (zero vertex reuse, valid nesting),
        // and delete edge (1,1) from a copy of g12 so ONLY the cover-edge check fails.
        adj[1].erase(remove(adj[1].begin(), adj[1].end(), make_pair(1, 1)), adj[1].end());
        expected_reason = "NON_EDGE";
    } else if (mode == "--corrupt-unnested") {
        // Keep all edges valid and exact partition, split {1,2}-chain into {1} and {2}
        // so two length-1 chains occupy disjoint rank sets {1} and {2}.
        chains[2] = {{1,1}};
        chains.push_back({{2,1}});
        expected_reason = "NOT_NESTED";
    } else {
        fprintf(stderr, "ERROR: unknown mode %s\n", mode.c_str());
        return 1;
    }

    if (validate_nesting(r, adj, chains, &reason)) {
        fprintf(stderr, "ERROR: validator failed to reject %s\n", mode.c_str());
        return 1;
    }
    if (reason != expected_reason) {
        fprintf(stderr, "ERROR: %s rejected with wrong reason %s (expected %s)\n",
                mode.c_str(), reason.c_str(), expected_reason.c_str());
        return 1;
    }
    printf("EXPECTED_REJECT:%s\n", reason.c_str());
    return 42;
}

int main(int argc, char** argv) {
    if (argc > 1) {
        string arg = argv[1];
        if (arg == "--corrupt-collision" || arg == "--corrupt-nonedge" || arg == "--corrupt-unnested") {
            return run_isolated_corrupt(arg);
        }
        fprintf(stderr, "Unknown argument: %s\n", argv[1]);
        return 1;
    }
    mt19937 rng(20261230);
    int total = 0;
    vector<tuple<int,int,int>> t1 = {
        {6,8,12}, {6,9,12}, {5,8,13}, {6,8,13}, {6,9,13},
        {7,10,14}, {7,11,14}, {8,12,16}, {10,15,20}, {12,18,24},
        {16,24,32}, {20,30,40}, {30,45,60}, {17,23,34}, {19,25,38}, {19,40,57}
    };
    for (auto [r0, r1, r2] : t1) { test_theorem_1(r0, r1, r2, 200, rng); total += 200; }
    printf("Theorem 1 (Rank-3 F_q): %zu tuples x 200 = %zu posets PASS (validate_nesting: 0 failures)\n", t1.size(), t1.size() * 200);

    vector<tuple<int,int,int>> t2 = {
        {8,10,14}, {8,11,14}, {8,10,15}, {8,11,15}, {8,12,15},
        {9,12,16}, {9,13,17}, {10,15,18}, {10,15,19}, {12,18,22}, {12,18,23},
        {13,30,36}, {15,35,42}, {17,40,48}, {20,30,39}
    };
    for (auto [r0, r1, r2] : t2) { test_theorem_2(r0, r1, r2, 200, rng); total += 200; }
    printf("Theorem 2 (Rank-3 N_012): %zu tuples x 200 = %zu posets PASS (validate_nesting: 0 failures)\n", t2.size(), t2.size() * 200);

    vector<tuple<int,int,int,int>> t5b = {
        {5,7,17,10}, {6,8,25,12}, {7,10,29,14}, {8,11,31,16}, {10,13,47,20}, {10,17,35,30}
    };
    for (auto [r0, r1, r2, r3] : t5b) { test_theorem_5bc_rank4(false, r0, r1, r2, r3, 200, rng); total += 200; }
    printf("Theorem 3(b) (Rank-4 peak-at-2, r0|r3): %zu tuples x 200 = %zu posets PASS (validate_nesting: 0 failures)\n", t5b.size(), t5b.size() * 200);

    vector<tuple<int,int,int,int>> t5c = {
        {5,7,10,17}, {6,8,12,25}, {7,10,14,29}, {8,11,16,31}, {10,13,20,47}, {10,17,30,35}
    };
    for (auto [r0, r1, r2, r3] : t5c) { test_theorem_5bc_rank4(true, r0, r1, r2, r3, 200, rng); total += 200; }
    printf("Theorem 3(c) (Rank-4 peak-at-3, r0|r2): %zu tuples x 200 = %zu posets PASS (validate_nesting: 0 failures)\n", t5c.size(), t5c.size() * 200);

    vector<tuple<int,int,int,int,int>> t5a = {
        {5,6,12,24,25}, {6,7,14,28,30}, {7,8,16,32,35}, {8,9,18,36,40}
    };
    for (auto [r0, r1, r2, r3, r4] : t5a) { test_theorem_5a_rank5(r0, r1, r2, r3, r4, 100, rng); total += 100; }
    printf("Theorem 3(a) (Rank-5 peak-at-4, r1|r2|r3, q*r0 in [r3,r4]): %zu tuples x 100 = %zu posets PASS (validate_nesting: 0 failures)\n", t5a.size(), t5a.size() * 100);
    printf("TOTAL COUPLED-FLOW CONSTRUCTIVE VERIFICATION: %d posets validated independently, 0 failures!\n", total);
    return 0;
}
