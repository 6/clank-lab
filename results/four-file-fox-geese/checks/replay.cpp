// Independent physical-board replay for the six-file theorem.
// Input is the sparse table of height, three sorted geese, fox, and mask.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int cutoff = 6;
constexpr int max_canonical_height = 36;
constexpr int max_physical_height = 46;
using Position = std::array<int,4>;
using Mask = unsigned char;
using Ranks = std::array<int,6>;

int triples(int n) { return n*(n-1)*(n-2)/6; }

class Assertions {
    std::array<std::vector<Mask>,max_canonical_height+1> masks;
    static size_t index(int h, const Position& s) {
        return size_t(triples(s[2])+s[1]*(s[1]-1)/2+s[0])*(3*h)+s[3];
    }
public:
    Assertions() {
        for (int h=1; h<=max_canonical_height; ++h)
            masks[h].resize(size_t(triples(3*h))*3*h);
    }
    Mask get(int h, const Position& s) const {return masks.at(h).at(index(h,s));}
    void set(int h,const Position& s, Mask m) {
        auto& slot=masks.at(h).at(index(h,s));
        if (slot) throw std::runtime_error("duplicate key");
        slot=m;
    }
};

Ranks anchors(int h, const Position& s) {
    Ranks r{0,s[0]/3,s[1]/3,s[2]/3,s[3]/3,h-1};
    std::sort(r.begin()+1,r.end()-1);
    return r;
}

bool bounded(const Ranks& r, int limit) {
    for (int i=1;i<6;++i) if (r[i]-r[i-1]>limit) return false;
    return true;
}

Mask lookup(const Assertions& table,int h,const Position& s) {
    auto r=anchors(h,s);
    Ranks cut{};
    for (int i=1;i<6;++i) {
        int gap=r[i]-r[i-1];
        cut[i]=cut[i-1]+std::min(gap,cutoff+gap%2);
    }
    Position small;
    for (int j=0;j<4;++j) {
        auto i=std::lower_bound(r.begin(),r.end(),s[j]/3)-r.begin();
        small[j]=3*cut[i]+s[j]%3;
    }
    return table.get(cut.back()+1,small);
}

void read_assertions(Assertions& table) {
    int h,m;
    Position s;
    while (true) {
        int n=scanf("%d%d%d%d%d%d",&h,&s[0],&s[1],&s[2],&s[3],&m);
        if (n==EOF && !ferror(stdin)) break;
        if (n!=6 || m<1 || m>255 || h<1 || h>max_canonical_height ||
            s[0]<0 || s[0]>=s[1] || s[1]>=s[2] || s[2]>=3*h ||
            s[3]<0 || s[3]>=3*h || std::find(s.begin(),s.begin()+3,s[3])!=s.begin()+3 ||
            !bounded(anchors(h,s),cutoff+1)) throw std::runtime_error("invalid row");
        table.set(h,s,m);
    }
}

long long goals(const Assertions& table) {
    long long n=0;
    for (int h=8;h<=max_physical_height;++h) for (int b=0;b+8<=h;++b) {
        for (int staggered : {0,1}) {
            int rear=3*b;
            Position s{rear,rear+1,rear+2,0};
            if (staggered) {
                s[0]+=b%2; s[1]+=b%2;
                s[2]=rear+3+(b%2 ? 0 : 2);
            }
            for (int f=3*(b+1);f<3*h;++f) {
                if (f==s[2]) continue;
                s[3]=f;
                bool star=((f/3-b)%2==0)==bool(staggered);
                int required=star ? 96 : 6;
                if ((lookup(table,h,s)&required)!=required)
                    throw std::runtime_error("missing goal assertion");
                ++n;
            }
        }
    }
    return n;
}

struct Step {int dest; bool forward;};

long long check(const Assertions& table, int h) {
    long long checked=0;
    const int n=3*h;
    std::vector<std::vector<Step>> moves(n);
    for (int p=0;p<n;++p) {
        int row=p/3, x=2*(p%3)+1-row%2;
        for (int dy : {-1,1}) for (int dx : {-1,1}) {
            int y=row+dy, col=x+dx;
            if (y>=0 && y<h && col>=0 && col<6)
                moves[p].push_back({3*y+col/2,dy>0});
        }
    }
    for (int a=0;a<n;++a) for (int b=a+1;b<n;++b) for (int c=b+1;c<n;++c)
    for (int f=0;f<n;++f) {
        if (f==a || f==b || f==c) continue;
        Position s{a,b,c,f};
        if (!bounded(anchors(h,s),cutoff+3)) continue;
        Mask m=lookup(table,h,s);
        if (!m) continue;
        ++checked;
        for (int turn : {0,1}) {
            // Union and intersection of child assertions for the same
            // survivor. Moving in star leaves the same board at zero.
            int one=(m&15)<<4, every=one|15;
            for (int piece=turn?3:0;piece<(turn?4:3);++piece) {
                for (Step v:moves[s[piece]]) {
                    if ((!turn && !v.forward) ||
                        std::find(s.begin(),s.end(),v.dest)!=s.end()) continue;
                    auto next=s; next[piece]=v.dest;
                    if (!turn) std::sort(next.begin(),next.begin()+3);
                    Mask child=lookup(table,h,next);
                    one|=child; every&=child;
                }
            }
            for (int comp : {0,1}) for (int side : {0,1}) {
                int base=4*comp+2*side;
                if ((m&(1<<(base+turn))) &&
                    !((side==turn?one:every)&(1<<(base+1-turn))))
                    throw std::runtime_error("unsafe survival assertion");
            }
        }
    }
    return checked;
}
}
int main() {
    try {
        Assertions table;
        read_assertions(table);
        auto goal_count=goals(table);
        long long checked=0;
        for(int h=1;h<=max_physical_height;++h) checked+=check(table,h);
        printf("PASS %lld physical goal tests, %lld positive physical representatives\n",goal_count,checked);
    } catch (const std::exception& e) {
        fprintf(stderr,"REJECT %s\n",e.what()); return 1;
    }
}
