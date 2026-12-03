#include <algorithm>
#include <cfenv>
#include <cmath>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// All floating arithmetic on Interval endpoints rounds toward +infinity.
// minus_lower stores the negative of the actual lower endpoint.
struct Interval {
    long double minus_lower;
    long double upper;
    Interval() : minus_lower(0), upper(0) {}
    explicit Interval(long double x) : minus_lower(-x), upper(x) {}
    Interval(long double m, long double u) : minus_lower(m), upper(u) {}
    bool valid() const {
        return std::isfinite(minus_lower) && std::isfinite(upper) && -minus_lower <= upper;
    }
    bool positive() const { return minus_lower < 0 && valid(); }
    bool negative() const { return upper < 0 && valid(); }
};

Interval operator+(Interval x, Interval y) {
    return {x.minus_lower+y.minus_lower, x.upper+y.upper};
}
Interval operator-(Interval x, Interval y) {
    return {x.minus_lower+y.upper, x.upper+y.minus_lower};
}
Interval operator*(Interval x, Interval y) {
    const auto [a,b] = x;
    const auto [c,d] = y;
    if (a <= 0) {
        if (c <= 0) return {a*(-c), b*d};
        if (d <= 0) return {b*c, (-a)*d};
        return {b*c, b*d};
    }
    if (b <= 0) {
        if (c <= 0) return {a*d, b*(-c)};
        if (d <= 0) return {b*(-d), a*c};
        return {a*d, a*c};
    }
    if (c <= 0) return {a*d, b*d};
    if (d <= 0) return {b*c, a*c};
    return {std::max(a*d,b*c), std::max(a*c,b*d)};
}
Interval divide_positive(Interval x, Interval y) {
    if (!y.positive()) throw std::runtime_error("division requires finite positive interval");
    return {x.minus_lower/(x.minus_lower >= 0 ? -y.minus_lower : y.upper),
            x.upper/(x.upper >= 0 ? -y.minus_lower : y.upper)};
}
Interval fraction(long double numerator, long double denominator) {
    return divide_positive(Interval(numerator), Interval(denominator));
}
Interval square(Interval x) {
    if (x.minus_lower <= 0) return {x.minus_lower*(-x.minus_lower), x.upper*x.upper};
    if (x.upper <= 0) return {x.upper*(-x.upper), x.minus_lower*x.minus_lower};
    const long double radius = std::max(x.minus_lower, x.upper);
    return {0, radius*radius};
}

template<class T>
std::vector<T> coefficients(int l, int d, bool radau) {
    // Reverse coefficients of a monic polynomial from its differential equation.
    std::vector<T> c(l+1);
    c[0] = 1;
    for (int j=1; j<=l; ++j) {
        T value = 0;
        if (radau) value = (l-j+1)*c[j-1];
        if (j>1) value -= (l-j+2)*(l-j+1)*c[j-2];
        c[j] = value / (j*(2*l+d-(radau ? 1 : 2)-j));
    }
    std::reverse(c.begin(), c.end());
    return c;
}

mpq_class exact_sign_value(int e, int d, int l) {
    const auto jacobi = coefficients<mpq_class>(e,d,true);
    auto remainder = coefficients<mpq_class>(l,d,false);
    std::vector<mpq_class> divisor(e+2);
    for (int i=0; i<=e; ++i) {
        divisor[i+1] += jacobi[i];
        divisor[i] -= jacobi[i];
    }
    for (int i=l; i>=e+1; --i) {
        const mpq_class lead = remainder[i];
        for (int j=0; j<=e; ++j) remainder[i-e-1+j] -= lead*divisor[j];
    }
    mpq_class moment=1;
    mpq_class value=0;
    for (int i=0; i<=e; i+=2) {
        value += moment*remainder[i];
        mpq_class factor(i+1,d+i);
        factor.canonicalize();
        moment *= factor;
    }
    return value;
}

struct Row { int e, a, b, tail, first, last; };

std::vector<Row> read_cover(const std::string& filename) {
    std::ifstream input(filename);
    if (!input) throw std::runtime_error("could not open manifest");
    std::vector<Row> rows;
    int e=2;
    int next_d=6;
    std::string line;
    while (std::getline(input,line)) {
        Row row{};
        std::istringstream tokens(line);
        std::string extra;
        if (!(tokens >> row.e >> row.a >> row.b >> row.tail >> row.first >> row.last) || tokens >> extra) {
            throw std::runtime_error("manifest row must contain six integers");
        }
        if (e > 63 || row.e != e || row.a != next_d || row.b < row.a || row.b > 4095) {
            throw std::runtime_error("dimension cover gap, overlap, or out-of-domain row at row " + std::to_string(rows.size()+1));
        }
        if (row.tail < 2*e+2 || row.tail > 4096 || row.tail % 2 || row.first != 2*e+1 || row.last != row.tail-1 || row.last < row.first) {
            throw std::runtime_error("degree cover gap, overlap, or inadmissible tail at row " + std::to_string(rows.size()+1));
        }
        rows.push_back(row);
        next_d = row.b+1;
        if (next_d == 4096) {
            ++e;
            next_d = e*e+2;
        }
    }
    if (e != 64) throw std::runtime_error("dimension cover ends before (63,4095)");
    return rows;
}

struct Recurrence {
    std::vector<Interval> multiplier;
    std::vector<Interval> subtractor;
    explicit Recurrence(int steps) : multiplier(steps), subtractor(steps) {}
};

// Compute transfer matrices over short blocks to preserve the cancellations
// inside each block. Values are certified by applying these interval matrices
// to the preceding block's last two enclosed values.
void evaluate(const Recurrence& r, std::vector<Interval>& y) {
    constexpr int block = 16;
    const int steps = r.multiplier.size();
    y[0] = Interval(1);
    for (int start=0; start<steps; start+=block) {
        const Interval p=y[start];
        const Interval q=start ? y[start-1] : Interval(0);
        Interval a(1), b(0), prior_a(0), prior_b(1);
        for (int j=start; j<std::min(steps,start+block); ++j) {
            const Interval next_a=r.multiplier[j]*a-r.subtractor[j]*prior_a;
            const Interval next_b=r.multiplier[j]*b-r.subtractor[j]*prior_b;
            prior_a=a;
            prior_b=b;
            a=next_a;
            b=next_b;
            y[j+1]=a*p+b*q;
        }
    }
}

struct Problem {
    int e, d, last;
    std::vector<Interval> diag, lower, norm, geg_multiplier;
    Recurrence jacobi, gegenbauer;
    std::vector<Interval> jacobi_values, gegen_values, tail_coef;
    std::vector<long double> diag_est, lower_est;
    Interval outside_weight;

    Problem(int e, int d, int last, int tail) : e(e), d(d), last(last), diag(e), lower(e), norm(e), geg_multiplier(last),
      jacobi(e-1), gegenbauer(last), jacobi_values(e), gegen_values(last+1), tail_coef(tail/2+1), diag_est(e), lower_est(e) {
        norm[0]=Interval(1);
        for (int j=0; j<e; ++j) {
            const long double k=2*j+d-2;
            diag[j]=fraction(-(d-2),k*(k+2));
            lower[j]=fraction(static_cast<long double>(j)*(j+d-2),k*k);
            diag_est[j]=diag[j].upper;
            lower_est[j]=lower[j].upper;
            if (j) norm[j]=norm[j-1]*lower[j];
            if (j<e-1) jacobi.subtractor[j]=lower[j];
        }
        for (int j=0; j<last; ++j) {
            geg_multiplier[j]=fraction(2*j+d-2,j+d-2);
            gegenbauer.subtractor[j]=fraction(j,j+d-2);
        }
        const int m=tail/2;
        tail_coef[0]=Interval(1);
        for (int k=1; k<=m; ++k) {
            tail_coef[k]=tail_coef[k-1]*fraction(static_cast<long double>(m-k+1)*(2*k-1),static_cast<long double>(k)*(d+2*k-3));
        }
        // Q(1) is accounted for by the endpoint's known Christoffel weight.
        Interval binomial(1);
        for (int j=1; j<=e; ++j) binomial=binomial*fraction(d+j-1,j);
        outside_weight=divide_positive(Interval(1),binomial*(Interval(1)+fraction(e,d+e-1)));
    }

    int estimated_count_below(long double x) const {
        long double pivot=diag_est[0]-x;
        int count=pivot<0;
        for (int j=1; j<e; ++j) {
            if (std::abs(pivot)<1e-100L) pivot=-1e-100L;
            pivot=diag_est[j]-x-lower_est[j]/pivot;
            count+=pivot<0;
        }
        return count;
    }

    long double bisection(int index) const {
        long double a=-1, b=1;
        for (int i=0; i<105; ++i) {
            const long double x=(a+b)*0.5;
            if (estimated_count_below(x)<=index) a=x;
            else b=x;
        }
        return (a+b)*0.5;
    }

    long double refine(long double x) const {
        for (int i=0; i<7; ++i) {
            long double prev=0, value=1, prev_derivative=0, derivative=0;
            for (int j=0; j<e; ++j) {
                long double a=x-diag_est[j], b=lower_est[j];
                const long double next=a*value-b*prev;
                const long double next_derivative=value+a*derivative-b*prev_derivative;
                prev=value;
                value=next;
                prev_derivative=derivative;
                derivative=next_derivative;
            }
            if (derivative==0) break;
            const long double correction=value/derivative;
            x-=correction;
            if (std::abs(correction)<1e-32L) break;
        }
        return x;
    }

    Interval jacobi_at(long double x) const {
        Recurrence recurrence(e);
        for (int j=0; j<e; ++j) {
            recurrence.multiplier[j]=Interval(x)-diag[j];
            recurrence.subtractor[j]=lower[j];
        }
        std::vector<Interval> values(e+1);
        evaluate(recurrence,values);
        return values.back();
    }

    bool try_bracket(long double center, int index, Interval& bracket, long double radius) const {
        const long double left=-((-center)+radius);
        const long double right=center+radius;
        if (!(left>-1 && right<1)) return false;
        const Interval a=jacobi_at(left);
        const Interval b=jacobi_at(right);
        const bool crossing=(e-index)%2 ? a.negative() && b.positive() : a.positive() && b.negative();
        if (crossing) bracket=Interval(-left,right);
        return crossing;
    }

    Interval node(int index, std::vector<long double>& seed, long double previous_upper) const {
        long double center=std::isfinite(seed[index]) ? refine(seed[index]) : bisection(index);
        Interval bracket;
        // Approximate location is heuristic. Disjoint certified sign-changing
        // brackets for the e roots establish all interior roots.
        for (int method=0; method<2; ++method) {
            for (long double radius=8e-31L; radius<=2e-7L; radius*=16) {
                if (try_bracket(center,index,bracket,radius) && -bracket.minus_lower>previous_upper) {
                    seed[index]=center;
                    return bracket;
                }
            }
            center=bisection(index);
        }
        throw std::runtime_error("could not certify Jacobi root bracket " + std::to_string(index));
    }

    Interval weight(Interval x) {
        for (int j=0; j<e-1; ++j) jacobi.multiplier[j]=x-diag[j];
        evaluate(jacobi,jacobi_values);
        Interval christoffel(1);
        for (int j=1; j<e; ++j) {
            christoffel=christoffel+divide_positive(square(jacobi_values[j]),norm[j]);
        }
        return divide_positive(Interval(1),christoffel*(Interval(1)-x));
    }

    Interval abs_envelope(Interval x) const {
        const Interval x2=square(x);
        const Interval y=Interval(1)-x2;
        Interval result(1), power(1);
        for (std::size_t k=1; k<tail_coef.size(); ++k) {
            power=power*y;
            result=result*x2+power*tail_coef[k];
        }
        return result;
    }

    void add_gegenbauer(Interval x, Interval w, int first, std::vector<Interval>& sums) {
        for (int j=0; j<last; ++j) gegenbauer.multiplier[j]=geg_multiplier[j]*x;
        evaluate(gegenbauer,gegen_values);
        for (int degree=first; degree<=last; ++degree) {
            sums[degree-first]=sums[degree-first]+w*gegen_values[degree];
        }
    }
};

void runtime_rounding_check() {
    if (!std::numeric_limits<long double>::is_iec559 || std::numeric_limits<long double>::digits != 113
        || std::fesetround(FE_UPWARD)) {
        throw std::runtime_error("binary128 upward rounding unavailable");
    }
    volatile long double one=1, small=std::numeric_limits<long double>::epsilon()/4;
    volatile long double tiniest=std::numeric_limits<long double>::denorm_min(), half=0.5;
    if (one+small!=std::nextafter(1.L,2.L) || -one+small!=std::nextafter(-1.L,0.L) || tiniest*half!=tiniest) {
        throw std::runtime_error("rounding or subnormal operations unavailable");
    }
}

int main(int argc, char** argv) {
    try {
        if (argc==5 && std::string(argv[1])=="--exact") {
            const int e=std::stoi(argv[2]), d=std::stoi(argv[3]), l=std::stoi(argv[4]);
            if (e<1 || e>63 || d<3 || d>4095 || l<2*e+1 || l>4096) return 2;
            const mpq_class value=exact_sign_value(e,d,l);
            std::cout << "{\"exact_monic_value\":\"" << value << "\"}\n";
            return value<0;
        }
        if (argc!=2 && argc!=4) {
            std::cerr << "usage: checker MANIFEST [FIRST_E LAST_E]\n";
            return 2;
        }
        const auto rows=read_cover(argv[1]);
        const int first_e=argc==4 ? std::stoi(argv[2]) : 2;
        const int last_e=argc==4 ? std::stoi(argv[3]) : 63;
        if (first_e<2 || last_e>63 || first_e>last_e) return 2;
        runtime_rounding_check();
        int sizes=0, zeros=0, degrees=0, num_nodes=0;
        int previous_e=0;
        long double degree_margin=1, tail_margin=1;
        std::vector<long double> seeds;
        for (const auto& row : rows) {
            if (row.e<first_e || row.e>last_e) continue;
            if (previous_e!=row.e) {
                previous_e=row.e;
                seeds.assign(row.e,std::numeric_limits<long double>::quiet_NaN());
            }
            for (int d=row.a; d<=row.b; ++d) {
                try {
                    Problem p(row.e,d,row.last,row.tail);
                    std::vector<Interval> sums(row.last-row.first+1,p.outside_weight);
                    Interval envelope(0);
                    long double prev_upper=-1;
                    for (int node=0; node<row.e; ++node) {
                        const Interval x=p.node(node,seeds,prev_upper);
                        prev_upper=x.upper;
                        const Interval w=p.weight(x);
                        envelope=envelope+w*p.abs_envelope(x);
                        p.add_gegenbauer(x,w,row.first,sums);
                    }
                    const Interval tail_gap=p.outside_weight-envelope;
                    if (!tail_gap.positive()) {
                        throw std::runtime_error("unproved tail at " + std::to_string(row.tail) + ": upper bound divided by endpoint lower weight " + std::to_string(envelope.upper/-p.outside_weight.minus_lower));
                    }
                    tail_margin=std::min(tail_margin,-tail_gap.minus_lower/p.outside_weight.upper);
                    for (int l=row.first; l<=row.last; ++l) {
                        const Interval q=sums[l-row.first];
                        if (d==row.e*row.e+2 && l==2*row.e+3) {
                            if (exact_sign_value(row.e,d,l)!=0) throw std::runtime_error("exact zero control failed");
                            ++zeros;
                        } else {
                            if (!q.positive()) {
                                throw std::runtime_error("unproved sign at degree " + std::to_string(l) + ": lower bound divided by endpoint lower weight " + std::to_string(-q.minus_lower/-p.outside_weight.minus_lower));
                            }
                            degree_margin=std::min(degree_margin,-q.minus_lower/p.outside_weight.upper);
                        }
                        ++degrees;
                    }
                    num_nodes+=row.e;
                    ++sizes;
                } catch (const std::exception& error) {
                    throw std::runtime_error("e="+std::to_string(row.e)+" d="+std::to_string(d)+" "+error.what());
                }
            }
        }
        if (zeros!=last_e-first_e+1) throw std::runtime_error("missing exact zero checks");
        std::cout << "{\"first_e\":" << first_e << ",\"last_e\":" << last_e << ",\"rows_in_cover\":" << rows.size()
                  << ",\"dimension_pairs\":" << sizes << ",\"finite_degrees\":" << degrees << ",\"exact_zeros\":" << zeros
                  << ",\"certified_nodes\":" << num_nodes << ",\"min_finite_relative_lower_approx\":" << degree_margin
                  << ",\"min_tail_relative_lower_approx\":" << tail_margin << "}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
