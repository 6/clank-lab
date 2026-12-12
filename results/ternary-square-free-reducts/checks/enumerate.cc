#include <algorithm>
#include <iostream>
#include <set>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

// For each suffix, its Z array gives the length of every common prefix
// with a subsequent suffix. A square of period p occurs exactly when Z[p] >= p.
std::set<std::string> successors(const std::string& word) {
    std::set<std::string> next;
    for (std::size_t start = 0; start + 1 < word.size(); ++start) {
        const std::string_view suffix(word.data() + start, word.size() - start);
        std::vector<std::size_t> z(suffix.size());
        std::size_t left = 0;
        std::size_t right = 0;
        for (std::size_t period = 1; 2 * period <= suffix.size(); ++period) {
            if (period < right) {
                z[period] = std::min(right - period, z[period - left]);
            }
            while (period + z[period] < suffix.size()
                    && suffix[z[period]] == suffix[period + z[period]]) {
                ++z[period];
            }
            if (period + z[period] > right) {
                left = period;
                right = period + z[period];
            }
            if (z[period] >= period) {
                next.insert(word.substr(0, start) + word.substr(start + period));
            }
        }
    }
    return next;
}

int main() {
    std::string word;
    std::string extra;
    if (!(std::cin >> word) || (std::cin >> extra)
            || word.find_first_not_of("012") != std::string::npos) {
        std::cerr << "expected one nonempty ternary word\n";
        return 2;
    }

    std::unordered_set<std::string> visited{word};
    std::vector<std::string> pending{word};
    std::set<std::string> terminal;
    while (!pending.empty()) {
        const std::string current = std::move(pending.back());
        pending.pop_back();
        const auto next = successors(current);
        if (next.empty()) {
            terminal.insert(current);
        }
        for (const auto& child : next) {
            if (visited.insert(child).second) {
                pending.push_back(child);
            }
        }
    }

    std::cout << visited.size() << ' ' << terminal.size() << '\n';
    for (const auto& reduct : terminal) {
        std::cout << reduct << '\n';
    }
}
