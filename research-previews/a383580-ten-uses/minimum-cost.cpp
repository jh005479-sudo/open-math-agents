#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

// Store the minimum number of signed copies of the first three weights
// needed for each absolute value. The last coefficient is tested directly.
struct Term { int sum; int cost; };
struct Verify {
    int n, t, cap;
    std::vector<unsigned char> cost;
    std::vector<int> touched;
    std::uint64_t tested = 0;
    std::vector<std::array<int,4>> winners;

    Verify(int budget, int target, int upper)
        : n(budget), t(target), cap(upper), cost(target + budget*upper + 1, 255) {}
    void insert(int v, int k) {
        v = std::abs(v);
        if (cost[v] == 255) touched.push_back(v);
        if (k < cost[v]) cost[v] = static_cast<unsigned char>(k);
    }
    std::vector<Term> pair(int a,int b) const {
        std::vector<Term> list;
        for (int x=-n;x<=n;++x) {
            int room=n-std::abs(x);
            for(int y=-room;y<=room;++y) list.push_back({a*x+b*y,std::abs(x)+std::abs(y)});
        }
        return list;
    }
    bool probe(int m,int d,int c) const {
        if (cost[m]<=n) return true;
        for (int k=1;k<=n;++k) {
            int budget=n-k, displacement=k*d;
            int lo=m-displacement;
            if (lo < -budget*c) break;
            if (cost[std::abs(lo)]<=budget || cost[m+displacement]<=budget) return true;
        }
        return false;
    }
    void run(int first,int last) {
        for(int a=first;a<=last;++a) for(int b=a;b<=cap/2;++b) {
            auto base=pair(a,b);
            for(int c=b;c<=cap/2;++c) {
                for (auto v:base) {
                    // Both signs of each pair sum are present, so only nonnegative
                    // coefficients of c are needed when recording absolute values.
                    for(int k=0;k<=n-v.cost;++k) insert(v.sum+k*c,v.cost+k);
                }
                int first_missing=1;
                while(first_missing<=t && cost[first_missing]<=n) ++first_missing;
                for(int d=c;d<=cap-c;++d) {
                    ++tested;
                    if(n*d<t) continue;
                    bool ok=true;
                    for(int m=first_missing;m<=t && ok;++m) ok=probe(m,d,c);
                    if(ok) winners.push_back({a,b,c,d});
                }
                for(auto i:touched) cost[i]=255;
                touched.clear();
            }
        }
    }
};
bool number(const char* s,int& x){
    std::string_view v(s);
    auto [end,err]=std::from_chars(v.data(),v.data()+v.size(),x);
    return err==std::errc{} && end==v.data()+v.size();
}
int main(int argc,char** argv){
    if(argc!=6) return 2;
    std::array<int,5> v{};
    for(int i=0;i<5;++i) if(!number(argv[i+1],v[i])) return 2;
    auto [n,t,V,lo,hi]=v;
    if(n<1||n>16||V<1||V>3200||t<1||t>8000||lo<0||lo>hi||hi>V/2) return 3;
    Verify verifier(n,t,V);
    verifier.run(lo,hi);
    std::cout<<verifier.tested<<' '<<verifier.winners.size()<<'\n';
    for(auto q:verifier.winners) std::cout<<q[0]<<' '<<q[1]<<' '<<q[2]<<' '<<q[3]<<'\n';
}
