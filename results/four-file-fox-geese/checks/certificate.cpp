// Decode run-length encoded decimal masks in the canonical board order described in the paper.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
using namespace std;

int main() {
    int remaining=0, mask=0;
    long long count = 0;
    for (int h = 1; h <= 36; ++h) {
        int n = 3*h;
        for (int c=n-1; c>=2; --c) for (int b=c-1; b>=1; --b)
        for (int a=b-1; a>=0; --a) for (int f=0; f<n; ++f) {
            if (f==a || f==b || f==c) continue;
            array<int,4> ranks{a/3,b/3,c/3,f/3};
            for (int i=3; i>0 && ranks[i]<ranks[i-1]; --i) swap(ranks[i],ranks[i-1]);
            if (ranks[0]>7 || h-1-ranks[3]>7 || ranks[1]-ranks[0]>7 ||
                ranks[2]-ranks[1]>7 || ranks[3]-ranks[2]>7) continue;
            ++count;
            if (!remaining) {
                if (scanf("%d%d",&remaining,&mask)!=2 || remaining<1 ||
                    remaining>8155392 || mask<0 || mask>255)
                    throw runtime_error("invalid mask run");
            }
            --remaining;
            if (mask) printf("%d %d %d %d %d %d\n",h,a,b,c,f,mask);
        }
    }
    char trailing;
    if (remaining || scanf(" %c",&trailing)!=EOF || ferror(stdin) || ferror(stdout))
        throw runtime_error("trailing or invalid certificate data");
    if (count != 8155392) throw runtime_error("canonical board count");
}
