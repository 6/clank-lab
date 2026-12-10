// Standalone C++17 checker for the width-six Figure 17 rank-gap certificate.
// Build: c++ -std=c++17 -O3 -DNDEBUG rank_gap_verifier_corrected.cpp -o rank_gap_verifier
// Run:   ./rank_gap_verifier [--cap K] [certificate-file|-]
//
// A row is h g1 g2 g3 f mask. h counts ranks and rank 0 is the rear endpoint.
// Squares are 3*r+i. The mask is decimal or 0x-prefixed hexadecimal.
// Blank lines and # comments are accepted. Duplicate rows are rejected.
// Omitted states and explicit zero masks supply no assertions.

#include <algorithm>
#include <array>
#include <charconv>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

namespace {

struct State {
    int height = 0;
    std::array<int, 4> piece{};  // Three sorted geese, then the fox.

    friend bool operator==(const State& a, const State& b) {
        return a.height == b.height && a.piece == b.piece;
    }
};

std::ostream& operator<<(std::ostream& out, const State& state) {
    out << state.height;
    for (int square : state.piece)
        out << ' ' << square;
    return out;
}

constexpr int default_cap = 4;
// Bound the largest representative and its square indices for int arithmetic.
constexpr int max_cap = (std::numeric_limits<int>::max() / 3 - 1) / 5 - 3;

int capped_gap(int gap, int cap) {
    return gap < cap ? gap : cap + ((gap - cap) & 1);
}

struct Layout {
    std::array<int, 6> ranks{};
    std::array<int, 4> anchor{};
    int count = 0;

    explicit Layout(const State& state) {
        std::array<int, 4> occupied;
        for (int i = 0; i < 4; ++i)
            occupied[i] = state.piece[i] / 3;
        auto sorted = occupied;
        // The goose ranks already increase weakly. Insert the fox rank.
        for (int i = 3; i > 0 && sorted[i] < sorted[i - 1]; --i)
            std::swap(sorted[i], sorted[i - 1]);

        ranks[count++] = 0;
        for (int rank : sorted)
            if (rank != ranks[count - 1])
                ranks[count++] = rank;
        if (state.height - 1 != ranks[count - 1])
            ranks[count++] = state.height - 1;

        int i = 0;
        for (int goose = 0; goose < 3; ++goose) {
            while (ranks[i] != occupied[goose])
                ++i;
            anchor[goose] = i;
        }
        i = 0;
        while (ranks[i] != occupied[3])
            ++i;
        anchor[3] = i;
    }

    State project(const State& state, const std::array<int, 6>& new_ranks) const {
        State result{new_ranks[count - 1] + 1};
        for (int i = 0; i < 4; ++i)
            result.piece[i] = 3 * new_ranks[anchor[i]] + state.piece[i] % 3;
        return result;
    }
};

State canonicalize(const State& state, int cap) {
    const Layout layout(state);
    std::array<int, 6> ranks{};
    for (int i = 1; i < layout.count; ++i)
        ranks[i] = ranks[i - 1] + capped_gap(layout.ranks[i] - layout.ranks[i - 1], cap);
    return layout.project(state, ranks);
}

using Mask = unsigned;
constexpr Mask low_block = 0x0f;
constexpr Mask left_turn = 0x55;
constexpr std::array<Mask, 2> survivor_to_move{0x11, 0x88};

std::uint64_t mix(std::uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

// Keep the normal case to eight bytes per hash slot, including its mask.
struct PackedCodec {
    using Entry = std::uint64_t;
    unsigned bits;

    Entry encode(const State& state, Mask mask) const {
        Entry packed = state.height;
        for (int square : state.piece)
            packed = (packed << bits) | static_cast<Entry>(square);
        return (packed << 8) | mask;
    }

    State decode(Entry entry) const {
        State state;
        const Entry field_mask = (Entry{1} << bits) - 1;
        entry >>= 8;
        for (int i = 3; i >= 0; --i) {
            state.piece[i] = static_cast<int>(entry & field_mask);
            entry >>= bits;
        }
        state.height = static_cast<int>(entry);
        return state;
    }

    static bool empty(Entry entry) { return entry == 0; }
    static Mask mask(Entry entry) { return static_cast<Mask>(entry & 255); }
    static std::uint64_t hash(Entry entry) { return mix(entry >> 8); }
    static bool same(Entry a, Entry b) { return (a >> 8) == (b >> 8); }
};

struct WideCodec {
    struct Entry {
        State state;
        Mask assertions = 0;
    };

    static Entry encode(const State& state, Mask mask) { return {state, mask}; }
    static State decode(const Entry& entry) { return entry.state; }
    static bool empty(const Entry& entry) { return entry.state.height == 0; }
    static Mask mask(const Entry& entry) { return entry.assertions; }
    static std::uint64_t hash(const Entry& entry) {
        const auto& p = entry.state.piece;
        const auto pair = [](int a, int b) {
            return (static_cast<std::uint64_t>(a) << 32) | static_cast<unsigned>(b);
        };
        return mix(mix(pair(entry.state.height, p[0])) ^ pair(p[1], p[2])) ^
               mix(static_cast<unsigned>(p[3]));
    }
    static bool same(const Entry& a, const Entry& b) { return a.state == b.state; }
};

template <class Codec>
class Table {
    using Entry = typename Codec::Entry;
    Codec codec_;
    std::vector<Entry> slots_ = std::vector<Entry>(16);
    std::size_t size_ = 0;

    static std::size_t slot(const Entry& entry, const std::vector<Entry>& slots) {
        const std::size_t wrap = slots.size() - 1;
        std::size_t i = Codec::hash(entry) & wrap;
        while (!Codec::empty(slots[i]) && !Codec::same(slots[i], entry))
            i = (i + 1) & wrap;
        return i;
    }

    void grow() {
        std::vector<Entry> next(slots_.size() * 2);
        for (const auto& entry : slots_)
            if (!Codec::empty(entry))
                next[slot(entry, next)] = entry;
        slots_.swap(next);
    }

public:
    explicit Table(Codec codec) : codec_(codec) {}

    bool insert(const State& state, Mask mask) {
        const Entry entry = codec_.encode(state, mask);
        auto i = slot(entry, slots_);
        if (!Codec::empty(slots_[i]))
            return false;
        if (size_ == slots_.size() - slots_.size() / 4) {
            grow();
            i = slot(entry, slots_);
        }
        slots_[i] = entry;
        ++size_;
        return true;
    }

    Mask get(const State& state) const {
        const Entry key = codec_.encode(state, 0);
        return Codec::mask(slots_[slot(key, slots_)]);
    }

    template <class Visitor>
    bool visit_positive(Visitor&& visit) const {
        for (const auto& entry : slots_)
            if (const Mask mask = Codec::mask(entry))
                if (!visit(codec_.decode(entry), mask))
                    return false;
        return true;
    }

    std::size_t size() const { return size_; }
};

bool space(char c) {
    return std::isspace(static_cast<unsigned char>(c)) != 0;
}

std::string_view token(std::string_view& line) {
    while (!line.empty() && space(line.front()))
        line.remove_prefix(1);
    std::size_t length = 0;
    while (length < line.size() && !space(line[length]) && line[length] != '#')
        ++length;
    const auto word = line.substr(0, length);
    line.remove_prefix(length);
    return word;
}

bool read_number(std::string_view word, int& number, bool hex_allowed = false) {
    int base = 10;
    if (hex_allowed && word.size() > 2 && word[0] == '0' &&
        (word[1] == 'x' || word[1] == 'X')) {
        base = 16;
        word.remove_prefix(2);
    }
    if (word.empty() || word.front() == '-')
        return false;
    const auto end = word.data() + word.size();
    const auto parsed = std::from_chars(word.data(), end, number, base);
    return parsed.ec == std::errc{} && parsed.ptr == end;
}

bool legal_state(const State& s, int cap) {
    if (s.height < 2 || s.height > 1 + 5 * (cap + 1))
        return false;
    for (int square : s.piece)
        if (square < 0 || square >= 3 * s.height)
            return false;
    const auto& p = s.piece;
    return p[0] < p[1] && p[1] < p[2] &&
           p[3] != p[0] && p[3] != p[1] && p[3] != p[2];
}

template <class Codec>
bool read_table(std::istream& in, Table<Codec>& table, int cap) {
    std::string text;
    std::size_t line_number = 0;
    while (std::getline(in, text)) {
        ++line_number;
        std::string_view line(text);
        auto word = token(line);
        if (word.empty())
            continue;
        State s;
        int mask = 0;
        bool valid = read_number(word, s.height);
        for (int& square : s.piece)
            valid = read_number(token(line), square) && valid;
        valid = read_number(token(line), mask, true) && valid;
        const char* error = nullptr;
        if (!valid || mask > 255 || !token(line).empty())
            error = "expected h g1 g2 g3 f mask with mask in 0..255";
        else if (!legal_state(s, cap))
            error = "illegal board or square indices";
        else if (!(canonicalize(s, cap) == s))
            error = "row is not canonical at this cap";
        else if (!table.insert(s, static_cast<Mask>(mask)))
            error = "duplicate canonical state";
        if (error) {
            std::cerr << "line " << line_number << ": " << error << '\n';
            return false;
        }
    }
    if (in.bad() || !in.eof()) {
        std::cerr << "error reading certificate after line " << line_number << '\n';
        return false;
    }
    return true;
}

// Visit a direct canonical board and all ways to stretch its capped gaps by
// two ranks. For any physical source, retain d=q and replace d>q by q+2.
// Every changed gap is still at least 3, so this preserves enabled moves.
// A moved piece can split a source gap into 1 and d-1, or remove an anchor
// and join intervals. Any successor interval affected by the deletion thus
// contains at least d'-1 >= K ranks of a shortened gap. Its parity and
// saturated cap are unchanged. This applies also at either board endpoint.
template <class Visitor>
bool visit_representatives(const State& source, int cap, Visitor&& visit) {
    const Layout layout(source);
    unsigned stretchable = 0;
    for (int i = 1; i < layout.count; ++i)
        if (layout.ranks[i] - layout.ranks[i - 1] >= cap)
            stretchable |= 1u << (i - 1);
    for (unsigned stretch = 0;; stretch = (stretch - stretchable) & stretchable) {
        std::array<int, 6> ranks{};
        int offset = 0;
        for (int i = 1; i < layout.count; ++i) {
            offset += 2 * static_cast<int>((stretch >> (i - 1)) & 1u);
            ranks[i] = layout.ranks[i] + offset;
        }
        if (!visit(layout.project(source, ranks)))
            return false;
        if (stretch == stretchable)
            return true;
    }
}

// Return false only if the visitor asks to stop, including after a witness.
template <class Visitor>
bool visit_moves(const State& s, int turn, Visitor&& visit) {
    const int first = turn == 0 ? 0 : 3;
    const int last = turn == 0 ? 3 : 4;
    for (int piece = first; piece < last; ++piece) {
        const int origin = s.piece[piece];
        const int rank = origin / 3;
        const int j0 = origin % 3 - (rank & 1);
        for (int dr = turn == 0 ? 1 : -1; dr <= 1; dr += 2) {
            const int destination_rank = rank + dr;
            if (destination_rank < 0 || destination_rank >= s.height)
                continue;
            for (int j = j0; j <= j0 + 1; ++j) {
                if (j < 0 || j >= 3)
                    continue;
                const int destination = 3 * destination_rank + j;
                const auto& p = s.piece;
                if (destination == p[0] || destination == p[1] ||
                    destination == p[2] || destination == p[3])
                    continue;
                State successor = s;
                auto& q = successor.piece;
                q[piece] = destination;
                if (turn == 0) {
                    if (q[0] > q[1])
                        std::swap(q[0], q[1]);
                    if (q[1] > q[2])
                        std::swap(q[1], q[2]);
                    if (q[0] > q[1])
                        std::swap(q[0], q[1]);
                }
                if (!visit(successor, origin, destination))
                    return false;
            }
        }
    }
    return true;
}

Mask before_toggle(Mask value, int turn) {
    return turn == 0 ? value >> 1 : value << 1;
}

int first_bit(Mask nonzero) {
    int bit = 0;
    while ((nonzero & 1u) == 0) {
        nonzero >>= 1;
        ++bit;
    }
    return bit;
}

template <class Codec>
bool verify_turn(const State& source, const State& representative, Mask mask,
                 int turn, const Table<Codec>& table, int cap) {
    const Mask asserted = mask & (left_turn << turn);
    Mask unwitnessed = asserted & survivor_to_move[turn];
    const Mask universal = asserted & ~survivor_to_move[turn];

    // The star move keeps the board, changes the mover, and uses up the star.
    const Mask star_success = before_toggle((mask & low_block) << 4, turn);
    const Mask bad_star = universal & ~low_block & ~star_success;
    if (bad_star) {
        std::cerr << "bit " << first_bit(bad_star) << " fails the universal star move at "
                  << source << " on representative " << representative << '\n';
        return false;
    }
    unwitnessed &= ~star_success;
    if (!(unwitnessed | universal))
        return true;

    bool bad_physical = false;
    visit_moves(representative, turn, [&](const State& moved, int from, int to) {
        const State successor = canonicalize(moved, cap);
        const Mask next = table.get(successor);
        const Mask success = before_toggle(next, turn);
        if (const Mask bad = universal & ~success) {
            std::cerr << "bit " << first_bit(bad) << " fails the universal move "
                      << from << " -> " << to << " at " << source
                      << " on representative " << representative
                      << ", successor " << successor << " mask " << next << '\n';
            bad_physical = true;
            return false;
        }
        unwitnessed &= ~success;
        return (unwitnessed | universal) != 0;
    });
    if (bad_physical)
        return false;
    if (unwitnessed) {
        std::cerr << "bit " << first_bit(unwitnessed) << " has no witness at "
                  << source << " on representative " << representative << '\n';
        return false;
    }
    return true;
}

template <class Codec>
bool verify_assertions(const Table<Codec>& table, int cap, std::uint64_t& reps) {
    return table.visit_positive([&](const State& source, Mask mask) {
        return visit_representatives(source, cap, [&](const State& rep) {
            ++reps;
            return verify_turn(source, rep, mask, 0, table, cap) &&
                   verify_turn(source, rep, mask, 1, table, cap);
        });
    });
}

template <class Visitor>
bool visit_goals(int cap, Visitor&& visit) {
    // South is forward (increasing rank). The canonical gaps are rear,
    // the fixed stagger step if present, the gap from the last goose rank
    // to the fox, and the gap from the fox to the top.
    // D = 1 + staggered + forward + top. A capped forward or top gap can
    // realize arbitrarily large D at fixed parity. A zero gap stays zero.
    for (int staggered = 0; staggered <= 1; ++staggered) {
        for (int b = 0; b <= cap + 1; ++b) {
            std::array<int, 3> geese{3 * b, 3 * b + 1, 3 * b + 2};
            if (staggered) {
                const int reflected = b & 1;
                geese = {3 * b + reflected, 3 * b + reflected + 1,
                         3 * (b + 1) + (reflected ? 0 : 2)};
            }
            for (int forward = 1 - staggered; forward <= cap + 1; ++forward) {
                const int distance = staggered + forward;
                const int fox_rank = b + distance;
                const bool star = (distance & 1) != staggered;
                const Mask required = 0x06u << (star ? 4 : 0);
                for (int top = 0; top <= cap + 1; ++top) {
                    if (distance + top < 7 && forward < cap && top < cap)
                        continue;
                    for (int file = 0; file < 3; ++file) {
                        const int fox = 3 * fox_rank + file;
                        if (fox == geese[2])
                            continue;  // Only the forward staggered goose can share this rank.
                        const State goal{fox_rank + top + 1,
                                         {geese[0], geese[1], geese[2], fox}};
                        if (!visit(goal, required))
                            return false;
                    }
                }
            }
        }
    }
    return true;
}

template <class Codec>
bool verify_goals(const Table<Codec>& table, int cap, std::uint64_t& goals) {
    return visit_goals(cap, [&](const State& s, Mask required) {
        ++goals;
        const Mask actual = table.get(s);
        if ((actual & required) == required)
            return true;
        std::cerr << "missing goal bits at " << s << ", required mask " << required
                  << ", supplied mask " << actual << '\n';
        return false;
    });
}

template <class Codec>
int verify(std::istream& input, int cap, Codec codec) {
    Table<Codec> table(codec);
    if (!read_table(input, table, cap))
        return 1;
    std::uint64_t reps = 0;
    if (!verify_assertions(table, cap, reps))
        return 1;
    std::uint64_t goals = 0;
    if (!verify_goals(table, cap, goals))
        return 1;
    std::cout << "verified " << table.size() << " rows, " << reps
              << " representatives of positive rows, " << goals << " goal states\n";
    return 0;
}

void usage(std::ostream& out) {
    out << "Usage: rank_gap_verifier [--cap K] [certificate-file|-]\n"
        << "Read standard input if no file is specified. Default K is " << default_cap
        << ".\n";
}

}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int cap = default_cap;
    std::string_view file;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "--help") {
            usage(std::cout);
            return 0;
        }
        if (arg == "--cap") {
            if (++i == argc || !read_number(argv[i], cap) || cap < 1 || cap > max_cap) {
                std::cerr << "cap must be an integer in 1.." << max_cap << '\n';
                return 2;
            }
        } else if (file.empty() && (arg == "-" || (!arg.empty() && arg[0] != '-'))) {
            file = arg;
        } else {
            usage(std::cerr);
            return 2;
        }
    }

    std::ifstream input_file;
    if (!file.empty() && file != "-") {
        input_file.open(std::string(file));
        if (!input_file) {
            std::cerr << "cannot open " << file << '\n';
            return 2;
        }
    }
    std::istream& input = input_file.is_open() ? input_file : std::cin;
    const unsigned last_square = 3 * (1 + 5 * (cap + 1)) - 1;
    unsigned bits = 0;
    for (unsigned n = last_square; n != 0; n >>= 1)
        ++bits;
    if (5 * bits + 8 <= 64)
        return verify(input, cap, PackedCodec{bits});
    return verify(input, cap, WideCodec{});
}
