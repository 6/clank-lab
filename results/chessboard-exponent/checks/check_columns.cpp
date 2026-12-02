// Independent certificate check, with wedges oriented by COLUMN order.
// Digits in a 9-digit base-10 integer are the occupied row+1 at each column.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>

using Face = std::uint64_t;
using Chain = std::unordered_map<Face, std::int64_t>;
constexpr std::array<Face, 9> place = {1,10,100,1000,10000,100000,1000000,10000000,100000000};

int row_at(Face f, int col) { return (f / place[col]) % 10; }

void append(Chain& result, Face f, std::int64_t a, int row, int col) {
    if (row_at(f, col)) throw std::logic_error("repeated column");
    for (int j = 0; j < 9; ++j) {
        int old = row_at(f, j);
        if (old == row + 1) throw std::logic_error("repeated row");
        if (old && j > col) a = -a;
    }
    result[f + (row + 1) * place[col]] += a;
}

Chain difference(const Chain& c, int r1, int j1, int r2, int j2) {
    Chain out;
    for (auto [f, a] : c) {
        if (!a) continue;
        append(out, f, a, r1, j1);
        append(out, f, -a, r2, j2);
    }
    return out;
}

Chain read_terms(std::istream& input) {
    Chain c;
    std::unordered_set<std::string> seen;
    std::string line;
    while (std::getline(input, line)) {
        if (line.size() != 9 || line[7] != ' ' || line[8] < '1' || line[8] > '8')
            throw std::runtime_error("malformed certificate line");
        if (!seen.insert(line.substr(0, 7)).second) throw std::runtime_error("duplicate face");
        Face f = 0;
        int count = 0, coefficient = line[8] - '0';
        for (int r = 0; r < 7; ++r) {
            int col = line[r] - '1';
            if (col == -1) continue;
            if (col < 0 || col > 7 || row_at(f, col)) throw std::runtime_error("invalid matching");
            for (int j = col + 1; j < 8; ++j)
                if (row_at(f, j)) coefficient = -coefficient;
            f += (r + 1) * place[col];
            ++count;
        }
        if (count != 6) throw std::runtime_error("wrong term degree");
        c[f] = coefficient;
    }
    if (!input.eof() || c.empty()) throw std::runtime_error("missing certificate");
    return c;
}

// Apply (1 - transposition) to the entire chain, five times in turn.
// Row transpositions keep the column orientation; a column transposition
// reverses it exactly when both exchanged columns are occupied.
Chain alternate(const Chain& c, int generator) {
    Chain out = c;
    for (auto [f, a] : c) {
        if (generator < 2) {
            Face h = 0;
            for (int j = 0; j < 9; ++j) {
                int v = row_at(f, j);
                if (v == 2 * generator + 1) ++v;
                else if (v == 2 * generator + 2) --v;
                h += v * place[j];
            }
            out[h] -= a;
        } else {
            int j = 2 * (generator - 2);
            int u = row_at(f, j), v = row_at(f, j+1);
            Face h = f - u * place[j] - v * place[j+1] + v * place[j] + u * place[j+1];
            out[h] += (u && v) ? a : -a;
        }
    }
    return out;
}

Chain boundary(const Chain& chain) {
    Chain out;
    for (auto [f, a] : chain) {
        if (!a) continue;
        for (int j = 0; j < 9; ++j) {
            int r = row_at(f, j);
            if (!r) continue;
            out[f - r * place[j]] += a;
            a = -a;
        }
    }
    return out;
}

bool vanishes(const Chain& chain) {
    for (auto [f, a] : chain) if (a) return false;
    return true;
}

void check(std::istream& input) {
    Chain c = read_terms(input);
    for (int g = 0; g < 5; ++g) c = alternate(c, g);
    Chain residual = boundary(difference(c, 7, 8, 8, 8));

    Chain z{{0, 1}};
    z = difference(z, 0, 6, 1, 6);
    z = difference(z, 2, 7, 3, 7);
    z = difference(z, 4, 0, 4, 1);
    z = difference(z, 5, 2, 5, 3);
    z = difference(z, 6, 4, 6, 5);
    z = difference(z, 7, 8, 8, 8);
    if (z.size() != 64 || !vanishes(boundary(z))) throw std::logic_error("generator error");
    for (auto [f, a] : z) residual[f] -= 3*a;

    Chain ninth;
    for (auto [f, a] : residual) {
        if (a % 9) throw std::runtime_error("square boundary differs from 3z modulo 9");
        if (a) ninth[f] = a/9;
    }
    if (!vanishes(boundary(ninth))) throw std::runtime_error("residual ninth is not a cycle");
    std::cout << "PASS column-oriented square, 64 generator faces, " << ninth.size()
              << " faces in the integral residual cycle\n";
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "Usage: check_columns filling.txt\n"; return 2; }
    try {
        std::ifstream input(argv[1]);
        check(input);
    } catch (const std::exception& e) {
        std::cerr << "REJECT: " << e.what() << '\n';
        return 1;
    }
}
