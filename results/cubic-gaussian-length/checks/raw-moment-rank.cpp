// Rank and minor replay for an integer matrix given as m n p followed by entries.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Matrix = std::vector<std::vector<int>>;

struct Witness {
    int det;
    std::vector<int> rows, cols;
};

int inv(int a, int p) {
    int x = 1;
    for (int k = p - 2; k; k /= 2) {
        if (k % 2) x = x * a % p;
        a = a * a % p;
    }
    return x;
}

// Row reduction scans original columns and records the labels of pivot rows.
Witness locate(Matrix a, int p) {
    int m = a.size(), n = a[0].size(), rank = 0;
    std::vector<int> labels(m);
    std::iota(labels.begin(), labels.end(), 0);
    Witness w{0, {}, {}};
    for (int j = 0; j < n && rank < m; ++j) {
        int i = rank;
        while (i < m && a[i][j] == 0) ++i;
        if (i == m) continue;
        std::swap(a[rank], a[i]);
        std::swap(labels[rank], labels[i]);
        w.rows.push_back(labels[rank]);
        w.cols.push_back(j);
        int unit = inv(a[rank][j], p);
        for (int r = rank + 1; r < m; ++r) {
            int factor = a[r][j] * unit % p;
            if (!factor) continue;
            for (int c = j; c < n; ++c)
                a[r][c] = (p * p + a[r][c] - factor * a[rank][c]) % p;
        }
        ++rank;
    }
    return w;
}

// On the original fixed minor, eliminate by column operations and track signs.
int minor_det(const Matrix& a, const Witness& w, int p) {
    int d = w.rows.size();
    Matrix sub(d, std::vector<int>(d));
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) sub[i][j] = a.at(w.rows[i]).at(w.cols[j]);
    int det = 1;
    for (int i = 0; i < d; ++i) {
        int j = i;
        while (j < d && !sub[i][j]) ++j;
        if (j == d) return 0;
        if (j != i) {
            for (auto& row : sub) std::swap(row[i], row[j]);
            det = p - det;
        }
        int pivot = sub[i][i], unit = inv(pivot, p);
        det = det * pivot % p;
        std::vector<int> factors(d);
        for (int c = i + 1; c < d; ++c) factors[c] = sub[i][c] * unit % p;
        for (int r = i + 1; r < d; ++r) {
            if (!sub[r][i]) continue;
            for (int c = i + 1; c < d; ++c)
                sub[r][c] = (p * p + sub[r][c] - factors[c] * sub[r][i]) % p;
        }
        // Row i goes out of subsequent blocks. Its off-diagonal entries
        // after the column operations are zero and need not be updated.
    }
    return det;
}

void print_vector(const std::string& label, const std::vector<int>& v) {
    std::cout << label;
    for (int i : v) std::cout << ' ' << i;
    std::cout << '\n';
}

Witness read_witness(const std::string& path, int m, int n, int p) {
    std::ifstream in(path);
    auto label = [&](const std::string& want) {
        std::string got;
        if (!(in >> got) || got != want) throw std::runtime_error("bad witness label");
    };
    int d = 0;
    Witness w{0, {}, {}};
    label("rank");
    if (!(in >> d) || d < 1 || d > std::min(m, n)) throw std::runtime_error("bad size");
    label("det");
    if (!(in >> w.det) || w.det < 1 || w.det >= p) throw std::runtime_error("bad determinant");
    auto indices = [&](const std::string& key, int bound) {
        label(key);
        std::vector<int> result(d);
        std::vector<bool> seen(bound);
        for (int& v : result) {
            if (!(in >> v) || v < 0 || v >= bound || seen[v])
                throw std::runtime_error("bad witness index");
            seen[v] = true;
        }
        return result;
    };
    w.rows = indices("rows", m);
    w.cols = indices("cols", n);
    std::string extra;
    if (in >> extra) throw std::runtime_error("trailing witness data");
    return w;
}

int main(int argc, char** argv) try {
    if (argc != 2 && argc != 3) throw std::runtime_error("usage: check MATRIX [WITNESS]");
    std::ifstream in(argv[1]);
    int m, n, p;
    if (!(in >> m >> n >> p) || m != 969 || n != 459 || p != 1009)
        throw std::runtime_error("bad matrix header");
    Matrix a(m, std::vector<int>(n));
    for (auto& row : a)
        for (int& v : row)
            if (!(in >> v) || v < 0 || v >= p) throw std::runtime_error("bad matrix entry");
    std::string extra;
    if (in >> extra) throw std::runtime_error("trailing matrix data");
    Witness w = argc == 2 ? locate(a, p) : read_witness(argv[2], m, n, p);
    int d = minor_det(a, w, p);
    if (argc == 3) {
        std::cout << "size " << w.rows.size() << " expected " << w.det << " actual " << d << '\n';
        return d == w.det ? 0 : 1;
    }
    if (d == 0) throw std::runtime_error("singular pivot minor");
    std::cout << "rank " << w.rows.size() << "\ndet " << d << '\n';
    print_vector("rows", w.rows);
    print_vector("cols", w.cols);
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
