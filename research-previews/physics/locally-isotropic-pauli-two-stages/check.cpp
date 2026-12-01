// Exact polytope and stabilizer checks for three and four independently twirled qubits.
// Build with c++ -std=c++20 -O2 -Wall -Wextra -Werror check.cpp -o check
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using I = std::int64_t;
using Mask = std::uint32_t;
using Row = std::array<I, 16>;
using Bits = std::vector<std::uint64_t>;

void require(bool b, const char* message) {
    if (!b) throw std::runtime_error(message);
}

int parity(unsigned x) { return std::popcount(x) % 2 ? -1 : 1; }
int pow3(unsigned x) {
    constexpr std::array<int,5> powers{1,3,9,27,81};
    return powers[std::popcount(x)];
}
void reduce(Row& v) {
    I divisor=0;
    for (I x:v) divisor=std::gcd(divisor,x);
    require(divisor>0,"zero vector");
    for (I& x:v) x/=divisor;
}
I dot(const Row& v, const Row& w, int size) {
    I s=0;
    for (int k=0;k<size;++k) s+=v[k]*w[k];
    return s;
}

struct Ray { Row values; Mask tight; };

bool edge(Mask common, const std::vector<Bits>& incidence) {
    // Count vertices on the minimal face shared by the endpoints. The ambient
    // dimension check before this function guarantees at least one shared row.
    int count=0;
    for (std::size_t word=0;word<incidence.front().size();++word) {
        std::uint64_t matches=~std::uint64_t{0};
        for (Mask m=common;m && matches;m&=m-1) matches &= incidence[std::countr_zero(m)][word];
        count+=std::popcount(matches);
        if (count>2) return false;
    }
    return count==2;
}

std::vector<Ray> vertices(int n) {
    const int size=1<<n;
    const Mask full=(1u<<size)-1;
    std::vector<Ray> rays;
    for (int j=0;j<size;++j) {
        Row v{}; v[j]=1;
        rays.push_back({v,full^(1u<<j)});
    }
    for (int s=0;s<size;++s) {
        Row pt{};
        for (int t=0;t<size;++t) pt[t]=parity(s & ~t)*pow3(s&t);
        std::vector<I> values;
        std::vector<int> pos,neg;
        std::vector<Ray> next;
        int nrows=size+s;
        std::vector<Bits> incidence(nrows,Bits((rays.size()+63)/64));
        for (std::size_t j=0;j<rays.size();++j) {
            const auto& ray=rays[j];
            // All row coefficients have absolute value at most 81. This
            // limit bounds dot products by 129600000 and crossing products
            // by 25920000000000, below the signed 64-bit maximum.
            require(std::all_of(ray.values.begin(),ray.values.end(),[](I x){return 0<=x && x<=100000;}),"ray bound");
            I val=dot(ray.values,pt,size);
            values.push_back(val);
            if (val>0) pos.push_back(static_cast<int>(j));
            if (val<0) neg.push_back(static_cast<int>(j));
            if (val>=0) next.push_back({ray.values,ray.tight|(val==0?(1u<<nrows):0u)});
            for (Mask m=ray.tight;m;m&=m-1)
                incidence[std::countr_zero(m)][j/64]|=std::uint64_t{1}<<(j%64);
        }
        std::unordered_map<Mask,bool> known;
        for (int i:pos) for (int j:neg) {
            Mask common=rays[i].tight&rays[j].tight;
            if (std::popcount(common)<size-2) continue;
            auto [it,fresh]=known.try_emplace(common,false);
            if (fresh) it->second=edge(common,incidence);
            if (!it->second) continue;
            Row v{};
            for (int k=0;k<size;++k)
                v[k]=values[i]*rays[j].values[k]-values[j]*rays[i].values[k];
            reduce(v);
            next.push_back({v,common|(1u<<nrows)});
        }
        std::set<Row> check;
        for (const auto& r:next) require(check.insert(r.values).second,"duplicate ray");
        rays.swap(next);
    }
    return rays;
}

void walsh(Row& v,int n) {
    const int size=1<<n;
    for (int step=1;step<size;step*=2)
        for (int j=0;j<size;++j) if (!(j&step)) {
            I u=v[j], w=v[j+step];
            v[j]=u+w; v[j+step]=u-w;
        }
}

std::vector<Row> graph_profiles(int n) {
    int size=1<<n, edges=n*(n-1)/2;
    std::set<Row> unique;
    for (unsigned g=0;g<(1u<<edges);++g) {
        std::array<int,4> adj{};
        int bit=0;
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j,++bit) if ((g>>bit)&1) {
            adj[i]|=1<<j;adj[j]|=1<<i;
        }
        for (int label=0;label<size;++label) {
            Row v{};
            for (int x=0;x<size;++x) {
                int z=0;
                for (int i=0;i<n;++i) if ((x>>i)&1) z^=adj[i];
                v[x|z]+=parity(x&label);
            }
            walsh(v,n);
            unique.insert(v);
        }
    }
    return {unique.begin(),unique.end()};
}

bool can_correct(const Row& data,const Row& graph,int size) {
    I num=0, den=1;
    for (int j=0;j<size;++j) if (data[j]<0) {
        if (graph[j]>=0) return false;
        if ((-data[j])*den>num*(-graph[j])) {num=-data[j]; den=-graph[j];}
    }
    for (int j=0;j<size;++j) if (data[j]*den<num*graph[j]) return false;
    return true;
}

void run(int n) {
    const int size=1<<n;
    auto rays=vertices(n);
    const auto graphs=graph_profiles(n);
    std::vector<Row> fourier;
    for (const auto& r:rays) {
        Row v{};
        for (int a=0;a<size;++a) for (int t=0;t<size;++t)
            v[a]+=r.values[t]*parity(a&t)*pow3(t&~a);
        reduce(v);
        // Every individual Walsh output is then at most 2000^2*4^4;
        // multiplying by a graph numerator of magnitude <=16 remains safe.
        require(v[0]>0 && std::all_of(v.begin(),v.end(),[](I x){return -2000<=x && x<=2000;}),"Fourier bound");
        fourier.push_back(v);
    }
    std::uint64_t local=0,mixed=0;
    for (std::size_t i=0;i<fourier.size();++i) for (std::size_t j=0;j<=i;++j) {
        Row d{};
        for (int a=0;a<size;++a) d[a]=fourier[i][a]*fourier[j][a]*pow3(a);
        walsh(d,n);
        if (*std::min_element(d.begin(),d.begin()+size)>=0) {++local;continue;}
        require(std::any_of(graphs.begin(),graphs.end(),[&](const Row& g){return can_correct(d,g,size);}),"missing positive decomposition");
        ++mixed;
    }
    std::cout<<n<<" qubits: "<<rays.size()<<" PPT extremal channels, "<<graphs.size()
             <<" graph profiles, "<<local<<" local endpoint mixtures, "<<mixed
             <<" additional pairs using one graph, "<<local+mixed<<" unordered pairs.\n";
    require(rays.size()==(n==3?24u:2818u),"unexpected number of extremal channels");
    require(local+mixed==(n==3?300u:3971971u),"incomplete pair count");
    if (n==3) require(mixed==0,"failed full local separability in three qubits");
    if (n==4) require(mixed>0,"missing four-site distinction");
}

int main() { run(3);run(4); }
