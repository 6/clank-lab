// Independent exact integer counter for rank-3 reduced profiles NM(r0, r1, r2, r0)
// with r0 < r1 < r2. Recomputes Table 1, Table 2 (the eight residual profiles of
// Corollary 2 closed by [ENSST11, Theorem 1.4(c)] / [CL18, Theorem 2.4(c)]), and
// the smallest open reduced profiles (using the full Theorem 2 test together with
// prior work and Theorems 1, 4, 5, and 6), and compares every printed Table 1 cell,
// every full Table 2 cell (profile, range, formula, inequality, separators), and
// the printed Section 1 frontier peak and ordered quadruples against paper/paper.tex.
// Exits 42 on an expected table/frontier mismatch or perturbed f-value failure so
// check.sh distinguishes expected negative-control rejections from crashes.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

static long long ceil_div(long long a, long long b) {
    return (a + b - 1) / b;
}

static bool ensst_14c(long long r0, long long r1, long long r2, bool corrupt_f = false) {
    long long d1 = r1 - r0;
    long long d2 = r2 - r0;
    for (long long i = 1; i <= d1 - 1; ++i) {
        long long lhs = ceil_div(r0 * (1 + i), d2);
        long long rhs = (r0 * i) / d1;
        long long val = lhs - rhs;
        if (corrupt_f && r0 == 9 && r1 == 11 && r2 == 14 && i == 1) val -= 1;
        if (val < 0) return false;
    }
    return true;
}

static bool settled_prior(long long r0, long long r1, long long r2) {
    // [HLS09] ([CL18, Thm. 2.3])
    if (r1 >= r2 - ceil_div(r2, r0) + 1) return true;
    if (r1 == r0 + 1) return true;
    if (r2 > r0 * r1) return true;
    if (r2 % r1 == 0) return true;
    // [ENSST11, Thm. 1.4 + Erratum] ([CL18, Thm. 2.4])
    if (r1 % r0 == 0) return true;
    if (r1 % (r0 + 1) == 0) return true;
    if (r2 > r0 * r1 - r0 * std::gcd(r1, r2)) return true;
    if (ensst_14c(r0, r1, r2)) return true;
    // [CL18, Thms. 2.5-2.6]
    if ((r2 - 1) % r0 == 0 && (r2 - 1) % r1 == 0) return true;
    long long k = r1 / r0;
    long long t = r1 % r0;
    if (k >= 1 && t <= k) return true;
    return false;
}

static bool settled_thm1(long long r0, long long r1, long long r2) {
    return (r2 / r0) * r0 >= r1;
}

static bool settled_cor2ab(long long r0, long long r1, long long r2) {
    long long k = r1 / r0;
    if (r2 >= (k + 1) * (r0 - 1)) return true;
    long long d = r2 / r1;
    long long rho = r2 % r0;
    if (r2 >= (d + 1) * r0 && rho * (r0 - rho) < r2) return true;
    return false;
}

// Full Theorem 2 (N_012 balanced star-partition criterion) over all valid (a, b).
static bool settled_thm2(long long r0, long long r1, long long r2) {
    long long d = r2 / r1;
    long long s = r2 % r1;
    long long q = r2 / r0;
    long long rho = r2 % r0;
    for (long long a = 1; a <= r0; ++a) {
        long long b_lo = max(1LL, r0 + 1 - a);
        for (long long b = b_lo; b <= r0 - 1; ++b) {
            long long c = a + b - r0;
            long long lhs = (q * a + max(0LL, a + rho - r0)) + ceil_div(r2 * b, r0) - r2;
            long long rhs = d * (c - 1) + min(c - 1, s);
            if (!(lhs > rhs)) return false;
        }
    }
    return true;
}

static bool settled_thm4(long long r0, long long r1) {
    long long t = r1 % r0;
    return t * (r0 - t) < r1;
}

static bool settled_thm5(long long r0, long long r1) {
    long long k = r1 / r0;
    long long t = r1 % r0;
    return (k >= 1 && t == k + 1 && (k + 1) * (k + 2) <= r0 && r0 < (k + 1) * (k + 3));
}

static bool settled_thm6(long long r0, long long r1, long long r2) {
    long long t = r1 % r0;
    long long tp = min(t, r0 - t);
    return 2 * tp * (r0 - 2 * tp) + r0 * (r2 - r1) < 2 * r1;
}

static string trim(const string& s) {
    size_t b = s.find_first_not_of(" \t\r\n");
    if (b == string::npos) return "";
    size_t e = s.find_last_not_of(" \t\r\n");
    return s.substr(b, e - b + 1);
}

static string format_commas(long long n) {
    string s = to_string(n);
    string out;
    int len = (int)s.size();
    for (int i = 0; i < len; ++i) {
        if (i > 0 && (len - i) % 3 == 0) out.push_back(',');
        out.push_back(s[i]);
    }
    return out;
}

static vector<string> extract_table_rows(const string& tex, const string& label) {
    string marker = "\\label{" + label + "}";
    size_t pos = tex.find(marker);
    if (pos == string::npos) {
        fprintf(stderr, "PARSE_ERROR: missing %s in TeX file\n", marker.c_str());
        exit(1);
    }
    size_t mid = tex.find("\\midrule", pos);
    size_t bot = tex.find("\\bottomrule", mid);
    if (mid == string::npos || bot == string::npos) {
        fprintf(stderr, "PARSE_ERROR: missing \\midrule/\\bottomrule after %s\n", marker.c_str());
        exit(1);
    }
    string body = tex.substr(mid + 8, bot - (mid + 8));
    vector<string> rows;
    istringstream iss(body);
    string line;
    while (getline(iss, line)) {
        line = trim(line);
        if (line.empty() || line[0] == '%') continue;
        size_t bs = line.rfind("\\\\");
        if (bs != string::npos) line = trim(line.substr(0, bs));
        rows.push_back(line);
    }
    return rows;
}

static vector<string> split_cells(const string& row) {
    vector<string> cells;
    size_t start = 0;
    while (true) {
        size_t amp = row.find('&', start);
        if (amp == string::npos) {
            cells.push_back(trim(row.substr(start)));
            break;
        }
        cells.push_back(trim(row.substr(start, amp - start)));
        start = amp + 1;
    }
    return cells;
}

int main(int argc, char** argv) {
    string tex_path = "paper/paper.tex";
    bool corrupt_f = false;
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--corrupt-f") {
            corrupt_f = true;
        } else if (arg == "--tex" && i + 1 < argc) {
            tex_path = argv[++i];
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 1;
        }
    }

    ifstream ifs(tex_path);
    if (!ifs) {
        fprintf(stderr, "ERROR: cannot open TeX file: %s\n", tex_path.c_str());
        return 1;
    }
    ostringstream oss;
    oss << ifs.rdbuf();
    string tex = oss.str();

    // 1. Recompute Table 1 and check EVERY printed cell verbatim against paper.tex (\label{tab:counts}).
    vector<string> t1_rows = extract_table_rows(tex, "tab:counts");
    vector<long long> expected_r0 = {6, 7, 8, 9, 10, 12, 16, 20};
    if (t1_rows.size() != expected_r0.size()) {
        fprintf(stderr, "TABLE1_MISMATCH: row count %zu != %zu\n", t1_rows.size(), expected_r0.size());
        return 42;
    }
    for (size_t idx = 0; idx < t1_rows.size(); ++idx) {
        vector<string> cells = split_cells(t1_rows[idx]);
        if (cells.size() != 7) {
            fprintf(stderr, "TABLE1_MISMATCH: row %zu has %zu cells (expected 7)\n", idx, cells.size());
            return 42;
        }
        long long r0 = expected_r0[idx];
        if (cells[0] != to_string(r0)) {
            fprintf(stderr, "TABLE1_MISMATCH: row %zu r0 cell '%s' != '%lld'\n",
                    idx, cells[0].c_str(), r0);
            return 42;
        }
        long long cnt[6] = {0, 0, 0, 0, 0, 0};
        for (long long r1 = r0 + 1; r1 < r0 * r0; ++r1) {
            for (long long r2 = r1 + 1; r2 <= r0 * r1; ++r2) {
                if (settled_prior(r0, r1, r2)) continue;
                cnt[0]++;
                if (settled_thm1(r0, r1, r2)) continue;
                cnt[1]++;
                if (settled_cor2ab(r0, r1, r2)) continue;
                cnt[2]++;
                if (settled_thm4(r0, r1)) continue;
                cnt[3]++;
                if (settled_thm5(r0, r1)) continue;
                cnt[4]++;
                if (settled_thm6(r0, r1, r2)) continue;
                cnt[5]++;
            }
        }
        for (int j = 0; j < 6; ++j) {
            string expected_cell = format_commas(cnt[j]);
            if (cells[j + 1] != expected_cell) {
                fprintf(stderr, "TABLE1_MISMATCH: r0=%lld col=%d printed='%s' expected='%s'\n",
                        r0, j + 1, cells[j + 1].c_str(), expected_cell.c_str());
                return 42;
            }
        }
    }
    printf("Table 1 verified against %s: all 8 rows (48 cells) match exact recomputation (PASS).\n",
           tex_path.c_str());

    // 2. Recompute Corollary 2 residual list and generate/compare EVERY full printed cell of Table 2 (\label{tab:residual}).
    vector<tuple<long long,long long,long long>> residual;
    for (long long r0 = 2; r0 <= 14; ++r0) {
        for (long long r1 = r0 + 1; r1 < r0 * r0; ++r1) {
            long long k = r1 / r0;
            for (long long r2 = r1 + 1; r2 <= r0 * r1; ++r2) {
                if (!(r0 <= 8 || r2 <= 14)) continue;
                if (settled_thm1(r0, r1, r2)) continue;
                if (r2 >= (k + 1) * (r0 - 1)) continue;
                if (r1 == r0 + 1 || r2 - r1 <= k) continue;
                if (settled_thm4(r0, r1)) continue;
                residual.push_back({r0, r1, r2});
            }
        }
    }

    vector<string> t2_rows = extract_table_rows(tex, "tab:residual");
    if (t2_rows.size() != residual.size()) {
        fprintf(stderr, "TABLE2_MISMATCH: row count %zu != computed %zu\n", t2_rows.size(), residual.size());
        return 42;
    }

    for (size_t idx = 0; idx < residual.size(); ++idx) {
        auto [r0, r1, r2] = residual[idx];
        vector<string> cells = split_cells(t2_rows[idx]);
        if (cells.size() != 3) {
            fprintf(stderr, "TABLE2_MISMATCH: (%lld,%lld,%lld,%lld) expected 3 columns, got %zu\n",
                    r0, r1, r2, r0, cells.size());
            return 42;
        }
        string expected_c0 = "$(" + to_string(r0) + ", " + to_string(r1) + ", " +
                             to_string(r2) + ", " + to_string(r0) + ")$";
        if (cells[0] != expected_c0) {
            fprintf(stderr, "TABLE2_MISMATCH: (%lld,%lld,%lld,%lld) profile cell '%s' != '%s'\n",
                    r0, r1, r2, r0, cells[0].c_str(), expected_c0.c_str());
            return 42;
        }
        long long max_i = r1 - r0 - 1;
        string expected_c1 = (max_i == 1)
            ? "$i = 1$"
            : ("$i \\in \\{1," + to_string(max_i) + "\\}$");
        if (cells[1] != expected_c1) {
            fprintf(stderr, "TABLE2_MISMATCH: (%lld,%lld,%lld,%lld) range cell '%s' != '%s'\n",
                    r0, r1, r2, r0, cells[1].c_str(), expected_c1.c_str());
            return 42;
        }
        long long d1 = r1 - r0, d2 = r2 - r0;
        ostringstream val_ss;
        val_ss << "$";
        for (long long i = 1; i <= max_i; ++i) {
            long long lhs = ceil_div(r0 * (1 + i), d2);
            long long rhs = (r0 * i) / d1;
            long long diff = lhs - rhs;
            if (i > 1) val_ss << ",\\ ";
            val_ss << "f(" << i << ") = " << lhs << " - " << rhs << " = " << diff;
        }
        if (max_i == 1) val_ss << " \\ge 0";
        val_ss << "$";
        string expected_c2 = val_ss.str();
        if (cells[2] != expected_c2) {
            fprintf(stderr, "TABLE2_MISMATCH: (%lld,%lld,%lld,%lld) value cell '%s' != '%s'\n",
                    r0, r1, r2, r0, cells[2].c_str(), expected_c2.c_str());
            return 42;
        }
        if (!ensst_14c(r0, r1, r2, corrupt_f)) {
            fprintf(stderr, "F_VALUE_NEG: (%lld,%lld,%lld,%lld) failed [ENSST11, 1.4(c)]%s\n",
                    r0, r1, r2, r0, corrupt_f ? " (perturbed f(1) by -1)" : "");
            return 42;
        }
    }
    printf("Table 2 verified against %s: all 8 residual rows (full printed cells, inequalities, separators) match (PASS).\n",
           tex_path.c_str());

    // 3. Compute the minimum open peak and ordered open reduced profiles under ALL criteria
    //    (prior work, Theorem 1, full Theorem 2, Theorem 4, Theorem 5, Theorem 6),
    //    and compare verbatim against the printed Section 1 frontier sentence in paper.tex.
    long long min_peak = -1;
    vector<tuple<long long,long long,long long>> open_min_peak;
    for (long long r2 = 3; r2 <= 60; ++r2) {
        vector<tuple<long long,long long,long long>> at_peak;
        for (long long r0 = 2; r0 < r2; ++r0) {
            for (long long r1 = r0 + 1; r1 < r2; ++r1) {
                if (settled_prior(r0, r1, r2) || settled_thm1(r0, r1, r2) ||
                    settled_thm2(r0, r1, r2) || settled_thm4(r0, r1) ||
                    settled_thm5(r0, r1) || settled_thm6(r0, r1, r2)) continue;
                at_peak.push_back({r0, r1, r2});
            }
        }
        if (!at_peak.empty()) {
            min_peak = r2;
            open_min_peak = at_peak;
            break;
        }
    }
    if (min_peak < 0) {
        fprintf(stderr, "FRONTIER_MISMATCH: no open profile found for r2 <= 60\n");
        return 42;
    }

    // Build the exact expected Section 1 TeX fragment:
    //   lie at peak $15$: $(9,11,15,9)$, $(9,12,15,9)$, and $(10,12,15,10)$.
    ostringstream front_ss;
    front_ss << "lie at peak $" << min_peak << "$: ";
    for (size_t i = 0; i < open_min_peak.size(); ++i) {
        auto [r0, r1, r2] = open_min_peak[i];
        if (i > 0) {
            if (open_min_peak.size() == 2) front_ss << " and ";
            else if (i + 1 == open_min_peak.size()) front_ss << ", and ";
            else front_ss << ", ";
        }
        front_ss << "$(" << r0 << "," << r1 << "," << r2 << "," << r0 << ")$";
    }
    front_ss << ".";
    string expected_frontier = front_ss.str();

    // Locate the Section 1 frontier clause ("lie at peak $...$.") after \section{Introduction}
    size_t intro_pos = tex.find("\\section{Introduction}");
    if (intro_pos == string::npos) {
        fprintf(stderr, "PARSE_ERROR: missing \\section{Introduction}\n");
        return 1;
    }
    size_t f_start = tex.find("lie at peak $", intro_pos);
    if (f_start == string::npos) {
        fprintf(stderr, "FRONTIER_MISMATCH: missing 'lie at peak $' clause in Section 1\n");
        return 42;
    }
    size_t f_end = tex.find('.', f_start);
    if (f_end == string::npos) {
        fprintf(stderr, "FRONTIER_MISMATCH: unterminated frontier sentence in Section 1\n");
        return 42;
    }
    string printed_frontier = tex.substr(f_start, f_end - f_start + 1);
    if (printed_frontier != expected_frontier) {
        fprintf(stderr, "FRONTIER_MISMATCH: printed '%s' != computed '%s'\n",
                printed_frontier.c_str(), expected_frontier.c_str());
        return 42;
    }
    printf("Section 1 frontier verified against %s (incl. full Theorem 2 test): %s (PASS).\n",
           tex_path.c_str(), printed_frontier.c_str());
    return 0;
}
