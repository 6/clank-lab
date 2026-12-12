// Enumerate one circular preference word per rotation orbit.
// Read the outcomes to query as n-length strings of digits on stdin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Count = std::uint32_t;
constexpr Word digit = 15;
constexpr int width = 4;

class Census {
    int n;
    unsigned circle;
    int prefixBits;
    Word prefixMask;
    int suffixCount = 1;
    std::vector<int> prefixIndex, suffixIndex;
    std::vector<Count> counts;
    std::array<std::array<int, 11>, 1 << 11> firstVacancy{};
    std::array<int, 11> choices{};
    std::vector<Word> queries;
    std::vector<std::vector<std::string>> witnesses;

    static Word encode(const std::string& word) {
        Word result = 0;
        for (int i = 0; i < static_cast<int>(word.size()); ++i)
            result |= Word(word[i] - '0') << (width * i);
        return result;
    }

    int index(Word outcome) const {
        return prefixIndex[outcome & prefixMask] + suffixIndex[outcome >> prefixBits];
    }

    void record(Word spots, unsigned vacant) {
        const int start = __builtin_ctz(vacant) + 1;
        const int shift = width * start;
        const Word beforeStart = (Word(1) << (shift - width)) - 1;
        const Word outcome = (spots >> shift) | ((spots & beforeStart) << (width * (n + 1) - shift));
        ++counts[index(outcome)];
        if (n == 10) {
            for (std::size_t q = 0; q < queries.size(); ++q) {
                if (outcome != queries[q]) continue;
                std::string word;
                for (int i = 0; i < n; ++i)
                    word += char('0' + (choices[i] + n + 1 - start) % (n + 1));
                witnesses[q].push_back(word);
            }
        }
    }

    void park(int car, Word spots, unsigned vacant) {
        if (car == n) {
            record(spots, vacant);
            return;
        }
        for (int choice = 0; choice <= n; ++choice) {
            choices[car] = choice;
            const int destination = firstVacancy[vacant][choice];
            const int chosenShift = width * choice;
            const Word displaced = (spots >> chosenShift) & digit;
            const Word moved = (spots & ~(digit << chosenShift)) | (Word(car) << chosenShift);
            park(car + 1, moved | (displaced << (width * destination)), vacant ^ (1u << destination));
        }
    }

public:
    explicit Census(int n)
        : n(n), circle((1u << (n + 1)) - 1), prefixBits(width * ((n + 1) / 2)),
          prefixMask((Word(1) << prefixBits) - 1),
          prefixIndex(prefixMask + 1, -1),
          suffixIndex(Word(1) << (width * n - prefixBits), -1) {
        for (int i = 2; i <= n / 2; ++i) suffixCount *= i;
        std::string perm(n, '0');
        std::iota(perm.begin(), perm.end(), '0');
        int rank = 0;
        do {
            const Word outcome = encode(perm);
            prefixIndex[outcome & prefixMask] = rank - rank % suffixCount;
            suffixIndex[outcome >> prefixBits] = rank % suffixCount;
            ++rank;
        } while (std::next_permutation(perm.begin(), perm.end()));
        counts.resize(rank);
        for (unsigned vacant = 1; vacant <= circle; ++vacant) {
            for (int choice = 0; choice <= n; ++choice) {
                const unsigned forward = vacant >> choice;
                firstVacancy[vacant][choice] = forward
                    ? choice + __builtin_ctz(forward) : __builtin_ctz(vacant);
            }
        }
    }

    void run() {
        for (std::string outcome; std::cin >> outcome;) {
            std::string sorted = outcome;
            std::sort(sorted.begin(), sorted.end());
            std::string identity(n, '0');
            std::iota(identity.begin(), identity.end(), '0');
            if (sorted != identity) throw std::runtime_error("invalid outcome");
            queries.push_back(encode(outcome));
            witnesses.emplace_back();
        }
        // In each orbit the first car prefers spot zero exactly once.
        park(1, 0, circle ^ 1u);
        const auto maximum = *std::max_element(counts.begin(), counts.end());
        std::cout << "total " << std::accumulate(counts.begin(), counts.end(), Word(0)) << '\n';
        std::cout << "max " << maximum << '\n';
        std::string perm(n, '0');
        std::iota(perm.begin(), perm.end(), '0');
        int rank = 0;
        do {
            if (counts[rank++] == maximum) std::cout << "maximizer " << perm << '\n';
        } while (std::next_permutation(perm.begin(), perm.end()));
        for (std::size_t q = 0; q < queries.size(); ++q) {
            std::cout << "query " << q << ' ' << counts[index(queries[q])] << '\n';
            for (const std::string& word : witnesses[q]) std::cout << "word " << q << ' ' << word << '\n';
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int n = std::stoi(argv[1]);
    if (n < 1 || n > 10) return 2;
    Census(n).run();
}
