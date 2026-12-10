// Standalone C++17 checker. See fox_geese_checker_receipt.md for the cover proof.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

constexpr int max_canonical_height = 1 + 4 * 5;
constexpr int square_count = 2 * max_canonical_height;
constexpr int missing = -1;
constexpr int left = 0;
constexpr int right = 1;
constexpr int zero = 0;
constexpr int minus_over = 1;
constexpr int minus_switch = 2;

constexpr int bit(int component, int survivor, int turn) {
    return 1 << (4 * component + 2 * survivor + turn);
}

constexpr int all_bits = (1 << 12) - 1;
constexpr int equality_mask(int component) {
    return bit(component, left, right) | bit(component, right, left);
}

struct Board {
    int n, g, h, f;
};

bool operator==(Board a, Board b) {
    return a.n == b.n && a.g == b.g && a.h == b.h && a.f == b.f;
}

std::string describe(Board p) {
    std::ostringstream out;
    out << p.n << ' ' << p.g << ' ' << p.h << ' ' << p.f;
    return out.str();
}

using Rows = std::array<int, 5>;

struct Anchors {
    Rows rows;
    int count;

    explicit Anchors(Board p) : rows{0, p.n - 1, p.g / 2, p.h / 2, p.f / 2} {
        std::sort(rows.begin(), rows.end());
        count = int(std::unique(rows.begin(), rows.end()) - rows.begin());
    }

    Board rebase(Board p, const Rows& new_rows) const {
        const auto map_square = [&](int id) {
            const auto row = std::find(rows.begin(), rows.begin() + count, id / 2);
            return 2 * new_rows[row - rows.begin()] + id % 2;
        };
        return {new_rows[count - 1] + 1, map_square(p.g), map_square(p.h),
                map_square(p.f)};
    }
};

Board canonical(Board p) {
    const Anchors anchors(p);
    Rows rows{};
    for (int i = 1; i < anchors.count; ++i) {
        const int gap = anchors.rows[i] - anchors.rows[i - 1];
        rows[i] = rows[i - 1] + std::min(gap, 4 + gap % 2);
    }
    return anchors.rebase(p, rows);
}

// The first representative is the canonical board. Each long gap independently
// takes its canonical length or that length plus two.
struct Representatives {
    Board source;
    Anchors anchors;
    int count = 1;

    explicit Representatives(Board p) : source(p), anchors(p) {
        for (int i = 1; i < anchors.count; ++i) {
            if (gap(i) >= 4) {
                count *= 2;
            }
        }
    }

    int gap(int i) const {
        return anchors.rows[i] - anchors.rows[i - 1];
    }

    Board at(int choice) const {
        Rows rows{};
        for (int i = 1; i < anchors.count; ++i) {
            int distance = gap(i);
            if (distance >= 4) {
                distance += 2 * (choice % 2);
                choice /= 2;
            }
            rows[i] = rows[i - 1] + distance;
        }
        return anchors.rebase(source, rows);
    }
};

std::vector<Board> canonical_positions() {
    std::vector<Board> positions;
    for (int n = 2; n <= max_canonical_height; ++n) {
        for (int g = 0; g < 2 * n; ++g) {
            for (int h = g + 1; h < 2 * n; ++h) {
                for (int f = 0; f < 2 * n; ++f) {
                    if (f != g && f != h) {
                        const Board position{n, g, h, f};
                        if (canonical(position) == position) {
                            positions.push_back(position);
                        }
                    }
                }
            }
        }
    }
    return positions;
}

class Masks {
    std::vector<int> values = std::vector<int>(
        (max_canonical_height + 1) * square_count * square_count * square_count,
        missing);

    static std::size_t index(Board p) {
        return ((p.n * square_count + p.g) * square_count + p.h) * square_count + p.f;
    }

public:
    int get(Board p) const { return values.at(index(p)); }
    void set(Board p, int mask) { values.at(index(p)) = mask; }
};

int decimal(std::string_view token) {
    if (!token.empty() && token.front() == '+') {
        token.remove_prefix(1);
        if (token.empty() || token.front() < '0' || token.front() > '9') {
            throw std::runtime_error("expected five decimal integers");
        }
    }
    int value = 0;
    const auto last = token.data() + token.size();
    const auto result = std::from_chars(token.data(), last, value, 10);
    if (result.ec != std::errc{} || result.ptr != last) {
        throw std::runtime_error("expected five decimal integers in range");
    }
    return value;
}

Masks read_masks(std::istream& input, const std::vector<Board>& positions) {
    Masks masks;
    std::string line;
    std::size_t line_number = 0;
    while (std::getline(input, line)) {
        ++line_number;
        try {
            std::istringstream row(line);
            std::array<int, 5> values{};
            std::string token;
            for (int& value : values) {
                if (!(row >> token)) {
                    throw std::runtime_error("expected five decimal integers");
                }
                value = decimal(token);
            }
            if (row >> token) {
                throw std::runtime_error("expected five decimal integers");
            }
            const auto [n, g, h, f, mask] = values;
            if (n < 2 || n > max_canonical_height || g < 0 || g >= h ||
                h >= 2 * n || f < 0 || f >= 2 * n || f == g || f == h) {
                throw std::runtime_error("invalid board or square ids");
            }
            if (mask < 0 || mask > all_bits) {
                throw std::runtime_error("mask must be in [0,4095]");
            }
            const Board p{n, g, h, f};
            if (!(canonical(p) == p)) {
                throw std::runtime_error("noncanonical position " + describe(p));
            }
            if (masks.get(p) != missing) {
                throw std::runtime_error("duplicate position " + describe(p));
            }
            masks.set(p, mask);
        } catch (const std::runtime_error& error) {
            throw std::runtime_error("line " + std::to_string(line_number) + ": " +
                                     error.what());
        }
    }
    if (input.bad() || !input.eof()) {
        throw std::runtime_error("could not read certificate");
    }
    for (Board p : positions) {
        if (masks.get(p) == missing) {
            throw std::runtime_error("missing position " + describe(p));
        }
    }
    return masks;
}

int column(int square) {
    return 2 * (square % 2) + 1 - (square / 2) % 2;
}

std::vector<Board> board_moves(Board p, int turn) {
    std::vector<Board> moves;
    const std::array<int, 3> pieces{p.g, p.h, p.f};
    for (int piece = (turn == left ? 0 : 2); piece < (turn == left ? 2 : 3);
         ++piece) {
        const int old = pieces[piece];
        for (int dr = (turn == left ? 1 : -1); dr <= 1; dr += 2) {
            const int row = old / 2 + dr;
            if (row < 0 || row >= p.n) {
                continue;
            }
            for (int j = 0; j < 2; ++j) {
                const int to = 2 * row + j;
                const int dc = column(to) - column(old);
                if ((dc != -1 && dc != 1) || to == p.g || to == p.h || to == p.f) {
                    continue;
                }
                auto moved = pieces;
                moved[piece] = to;
                if (moved[0] > moved[1]) {
                    std::swap(moved[0], moved[1]);
                }
                moves.push_back({p.n, moved[0], moved[1], moved[2]});
            }
        }
    }
    return moves;
}

int comparison_move(int component, int turn) {
    if (component == minus_over) {
        return turn == left ? minus_over : zero;
    }
    if (component == minus_switch) {
        return turn == left ? zero : minus_over;
    }
    return missing;
}

struct Successor {
    Board position;
    int mask;
};

struct SafetyCounts {
    std::uint64_t representatives = 0;
    std::uint64_t claims = 0;
};

SafetyCounts verify_safety(const std::vector<Board>& positions, const Masks& masks) {
    SafetyCounts counts;
    for (Board source : positions) {
        const Representatives reps(source);
        counts.representatives += reps.count;
        const int source_mask = masks.get(source);
        if (source_mask == 0) {
            continue;
        }
        for (int choice = 0; choice < reps.count; ++choice) {
            const Board p = reps.at(choice);
            for (int turn : {left, right}) {
                std::vector<Successor> successors;
                for (Board move : board_moves(p, turn)) {
                    const Board target = canonical(move);
                    successors.push_back({target, masks.get(target)});
                }
                for (int component : {zero, minus_over, minus_switch}) {
                    for (int survivor : {left, right}) {
                        if (!(source_mask & bit(component, survivor, turn))) {
                            continue;
                        }
                        ++counts.claims;
                        const bool own_turn = survivor == turn;
                        // Existential starts false. Universal starts true, also
                        // when the other side has no legal move.
                        bool valid = !own_turn;
                        std::string failed_move;
                        const int next_component = comparison_move(component, turn);
                        if (next_component != missing) {
                            valid = source_mask & bit(next_component, survivor, 1 - turn);
                            if (!valid && !own_turn) {
                                failed_move = "comparison move to c=" +
                                              std::to_string(next_component);
                            }
                        }
                        for (const auto& successor : successors) {
                            const bool good = successor.mask & bit(component, survivor, 1 - turn);
                            if (own_turn) {
                                valid = valid || good;
                            } else if (!good) {
                                valid = false;
                                failed_move = "board move to canonical " +
                                              describe(successor.position);
                                break;
                            }
                        }
                        if (!valid) {
                            throw std::runtime_error(
                                "safety failure at canonical " + describe(source) +
                                ", representative " + describe(p) +
                                ", bit " + std::to_string(4 * component + 2 * survivor + turn) +
                                (own_turn ? ": no legal witness" : ": " + failed_move));
                        }
                    }
                }
            }
        }
    }
    return counts;
}

struct GoalCounts {
    int staggered = 0;
    int level = 0;
    int level_zero = 0;
    int level_switch = 0;
};

GoalCounts verify_goals(const std::vector<Board>& positions, const Masks& masks) {
    GoalCounts counts;
    for (Board p : positions) {
        const int backfield = p.g / 2;
        const int fox_row = p.f / 2;
        if (p.n - backfield < 5 || fox_row <= backfield) {
            continue;
        }
        const int b_file = backfield % 2;
        const int c_file = 1 - b_file;
        const int c_next = 2 * (backfield + 1) + c_file;
        const bool staggered = p.g % 2 == b_file && p.h == c_next;
        const bool level = p.h / 2 == backfield;
        if (!staggered && !level) {
            continue;
        }

        int comparison = minus_over;
        const char* value = "E";
        if (level && backfield > 0 && p.f == c_next) {
            comparison = zero;
            value = "0";
            ++counts.level_zero;
        } else if (level && backfield > 0 && fox_row == backfield + 2) {
            comparison = minus_switch;
            value = "T";
            ++counts.level_switch;
        } else if (staggered) {
            ++counts.staggered;
        } else {
            ++counts.level;
        }

        const int required = equality_mask(comparison);
        if ((masks.get(p) & required) != required) {
            throw std::runtime_error(
                std::string(staggered ? "staggered " : "level ") + value +
                " goal missing at canonical " + describe(p) + " (requires bits " +
                std::to_string(4 * comparison + 1) + " and " +
                std::to_string(4 * comparison + 2) + ")");
        }
    }
    return counts;
}

void self_test(const std::vector<Board>& positions) {
    Masks masks;
    for (Board p : positions) {
        masks.set(p, 0);
    }
    const Board source{5, 8, 9, 0};
    masks.set(source, bit(zero, right, right));
    masks.set({5, 8, 9, 2}, bit(zero, right, left));
    // All shortest-representative obligations hold: Right can move to f=2
    // from source, and at the target both geese are immobile on the bottom.
    // The height-seven representative has neither of its targets marked.
    const std::string expected =
        "safety failure at canonical 5 8 9 0, representative 7 12 13 0, bit 3: no legal witness";
    std::string actual;
    try {
        verify_safety(positions, masks);
    } catch (const std::runtime_error& error) {
        actual = error.what();
    }
    if (actual != expected) {
        throw std::runtime_error("unexpected planted-gap result: " + actual);
    }
    // Supply a different witness for the longer representative.
    masks.set({7, 12, 13, 3}, bit(zero, right, left));
    const auto counts = verify_safety(positions, masks);
    std::cout << "PASS planted gap rejected: " << actual << '\n'
              << "PASS different concrete witnesses accepted in safety check"
              << " (classes=" << positions.size()
              << ", representatives=" << counts.representatives
              << ", claims=" << counts.claims << ")\n";
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: fox_geese_checker <certificate.txt | - | --self-test>\n";
        return 2;
    }
    try {
        const auto positions = canonical_positions();
        const std::string argument = argv[1];
        if (argument == "--self-test") {
            self_test(positions);
            return 0;
        }
        std::ifstream file;
        if (argument != "-") {
            file.open(argument);
            if (!file) {
                throw std::runtime_error("cannot open certificate: " + argument);
            }
        }
        const auto masks = read_masks(argument == "-" ? std::cin : file, positions);
        const auto safety = verify_safety(positions, masks);
        const auto goals = verify_goals(positions, masks);
        std::cout << "ACCEPT classes=" << positions.size()
                  << " representatives=" << safety.representatives
                  << " lifted_claims=" << safety.claims
                  << " staggered_E_classes=" << goals.staggered
                  << " level_E_classes=" << goals.level
                  << " level_zero_classes=" << goals.level_zero
                  << " level_T_classes=" << goals.level_switch << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "REJECT " << error.what() << '\n';
        return 1;
    }
}
