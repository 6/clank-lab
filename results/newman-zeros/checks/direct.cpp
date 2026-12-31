// Development tree generator. Certificates are checked independently.
// Compile with C++17 and link -lgmpxx -lgmp.
#include <gmpxx.h>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <stdexcept>
#include <string>
#include <vector>
using Z = mpz_class;
using Vec = std::vector<Z>;

void add(Vec& a, Z c, const Vec& b) {
    if (c != 0 && a.size()<b.size()) throw std::logic_error("short destination");
    if (c != 0)
        for (size_t i=0; i<b.size(); ++i) mpz_addmul(a[i].get_mpz_t(),c.get_mpz_t(),b[i].get_mpz_t());
}
Z dot(const Vec& a, const Vec& b) {
    if (a.size()>b.size()) throw std::logic_error("short dot product");
    Z s = 0;
    for (size_t i=0; i<a.size(); ++i) mpz_addmul(s.get_mpz_t(),a[i].get_mpz_t(),b[i].get_mpz_t());
    return s;
}
void primitive(Vec& a) {
    Z g=0;
    for (const Z& x : a) {
        g=gcd(g,x);
        if (g==1) return;
    }
    if (g==0) throw std::logic_error("lost a basis vector");
    for (auto& x : a) x/=g;
}

struct Pivot {
    Vec v;
    Z norm;
};
std::vector<Pivot> piv;
unsigned long nodes=0;


// Certificate mode. An internal '+' expands to all possible next bits.
// A '-' gives three integer vectors spanning a nonpositive subspace.
// A period case has a fixed prefix before any branching occurs.
struct Case {
    int r=-1, k=0, d=0, p=0;
    std::string a,b;
    bool guarded() const { return r==15; }
    int limit() const { return k ? k+16 : 71; }
    Vec normalize(const std::string& bits) const {
        Vec v;
        for (int i=0; i<int(bits.size()); ++i) {
            Z x=bits[i]-'0';
            if (p && i>=p) x-=bits[i-p]-'0';
            if (d && i>=d) x-=v[i-d];
            v.push_back(x);
        }
        return v;
    }
};
int coeff(int i) { return (i==25 || i==28) - (i==27); }
void emit(Vec v, int n, bool guard) {
    if (guard) {
        v.resize(n-1);
        v.insert(v.begin()+24,Z(0));
        for (int j=25;j<n;++j) v[24]+=coeff(j)*v[j];
    }
    v.resize(n);
    for (int i=0;i<n;++i) std::cout<<v[i]<<(i==n-1?'\n':' ');
}

// Given the orthogonal basis for one shorter prefix, border its Gram
// matrix by the next raw row. Null vectors are orthogonal to all old
// coordinates. A coupling to any one gives a hyperbolic plane.
void visit(std::string a, std::string b, const Vec& prev,
           std::vector<Vec> nulls, int neg, const Case* c=nullptr, Vec cut={}) {
    ++nodes;
    const int n=a.size(), last=n-1;
    Vec raw(n);
    if (c && c->k) {
        Vec x=c->normalize(a), z=c->normalize(b);
        for (int i=0; i<n; ++i) raw[i]=x[last]*x[i]-z[last]*z[i];
    } else {
        for (int i=0;i<n;++i)
            raw[i]=(a.back()-'0')*(a[i]-'0')-(b.back()-'0')*(b[i]-'0');
    }
    for (int i=1; i<n; ++i) raw[i]+=prev[i-1];
    Vec h=raw;
    if (c && c->guarded() && last>=24) {
        if (last==24) {
            visit(a+c->a[n],b+c->b[n],raw,nulls,neg,c,raw);
            return;
        }
        cut.push_back(raw[24]);
        for (int i=0; i<n; ++i)
            h[i]+=coeff(i)*raw[24]+coeff(last)*cut[i]+coeff(i)*coeff(last)*cut[24];
        h.erase(h.begin()+24);
    }
    const size_t rank=piv.size();
    std::vector<Z> y;
    Z scale=1;
    for (const auto& p : piv) {
        y.push_back(dot(p.v,h));
        scale=lcm(scale,p.norm/gcd(p.norm,y.back()));
    }
    Vec w(h.size());
    w.back()=scale;
    for (size_t i=0;i<rank;++i) if (y[i]!=0)
        add(w,(-scale*y[i])/piv[i].norm,piv[i].v);
    primitive(w);
    // w differs from a multiple of the last coordinate by old pivots.
    Z s=w.back()*dot(w,h);
    size_t j=0;
    while (j<nulls.size() && dot(nulls[j],h)==0) ++j;
    if (j==nulls.size()) {
        if (s==0) nulls.push_back(w);
        else {
            piv.push_back({w,s});
            neg+=s<0;
        }
    } else {
        Vec u=nulls[j];
        nulls.erase(nulls.begin()+j);
        Z t=w.back()*dot(u,h);
        // Remove the coupling to w from all remaining null vectors.
        for (auto& z : nulls) {
            Z r=w.back()*dot(z,h);
            for (auto& x : z) x*=t;
            add(z,-r,u);
            primitive(z);
        }
        if (s==0) {
            add(w,1,u);
            s=2*t;
        }
        // w and t*w-s*u are orthogonal, with opposite signs.
        Vec v=w;
        for (auto& x : v) x*=t;
        add(v,-s,u);
        Z g=0;
        for (auto x : v) g=gcd(g,x);
        primitive(v);
        piv.push_back({w,s});
        piv.push_back({v,(-s*t*t)/(g*g)});
        ++neg;
    }

    if (c) {
        if (n<c->k) {
            visit(a+c->a[n],b+c->b[n],raw,nulls,neg,c,cut);
        } else if (n>c->k && neg+nulls.size()>=3) {
            std::cout<<"-\n";
            int emitted=0;
            for (const auto& u : piv) if (u.norm<0 && emitted<3) {
                emit(u.v,n,c->guarded());
                ++emitted;
            }
            for (const auto& u : nulls) if (emitted<3) {
                emit(u,n,c->guarded());
                ++emitted;
            }
        } else {
            if (n>c->k) std::cout<<"+\n";
            if (n<c->limit())
                for (char x : std::string("01")) for (char y : std::string("01")) {
                    if (n==c->k) {
                        if (x==c->a[n] && y==c->b[n]) continue;
                        if (c->r<2 && !c->d && n%2 && x=='1' && y=='1') continue;
                    }
                    visit(a+x,b+y,raw,nulls,neg,c,cut);
                }
        }
    } else if (neg+nulls.size()<=2) {
        std::cout<<a<<' '<<b<<' '<<neg<<' '<<nulls.size()<<'\n';
        if (n<101)
            for (char x : std::string("01")) for (char z : std::string("01"))
                visit(a+x,b+z,raw,nulls,neg);
    }
    piv.resize(rank);
}

std::string word(std::string a, std::string x, int d, int k) {
    while (int(a.size())<=k) a+=x;
    a.resize(k+1);
    if (d) for (int j=k; j>=d; --j) a[j]+=a[j-d]-'0';
    return a;
}
int main(int argc, char** argv) {
    if (argc==1) visit("1","1",{},{},0);
    else {
        Case c;
        visit("1","1",{},{},0,&c);
        std::ifstream file(argv[1]);
        std::string a,x,b,y,q;
        int m;
        c.r=0;
        while (file>>a>>x>>b>>y>>m>>q) {
            c.p=x.size();
            for (int k=56;k<56+m;++k) {
                c.k=k;
                for (int d=0;d<=(c.r<2?19:0);d+=d?2:1) {
                    c.d=d;
                    c.a=word(a,x,d,k);
                    c.b=word(b,y,d,k);
                    visit("1","1",{},{},0,&c);
                }
            }
            ++c.r;
        }
        if (c.r!=22) throw std::runtime_error("bad table");
    }
    std::cerr<<nodes<<" nodes tested\n";
}
