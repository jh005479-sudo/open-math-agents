#include <algorithm>
#include <cmath>
#include <complex>
#include <functional>
#include <iostream>
#include <random>
#include <vector>

using C = std::complex<double>;
using V = std::vector<C>;
using Matrix = std::vector<V>;

C dot(const V& x,const V& y) {
    C z=0;
    for(size_t i=0;i<x.size();++i) z+=std::conj(x[i])*y[i];
    return z;
}
V project(const Matrix& basis,const V& x) {
    V out(x.size());
    for(const auto& e:basis) {
        const C a=dot(e,x);
        for(size_t i=0;i<x.size();++i) out[i]+=e[i]*a;
    }
    return out;
}
int trial(int n,int s,int m,std::mt19937_64& rng) {
    const int q=n-s, d=m-s;
    std::normal_distribution<double> normal(0,std::sqrt(0.5));
    auto gauss=[&](){double a=normal(rng); double b=normal(rng);return C(a,b);};
    double rsq=0;
    for(int j=0;j<=d;++j) rsq+=std::norm(gauss());
    const double R=std::sqrt(rsq/s);
    // Choosing the affine chart along the independently Gaussian active vector gives d free columns.
    V g(q);
    for(auto& x:g)x=gauss();
    Matrix basis;
    for(int j=0;j<d;++j) {
        V b(q);
        for(auto& x:b)x=gauss();
        for(int pass=0;pass<2;++pass)for(const V& e:basis) {
            const C a=dot(e,b);
            for(int i=0;i<q;++i)b[i]-=e[i]*a;
        }
        const double v=std::sqrt(std::real(dot(b,b)));
        if(v<1e-8)return 0;
        for(auto& x:b)x/=v;
        basis.push_back(b);
    }
    V fixed=project(basis,g);
    for(int i=0;i<q;++i) fixed[i]=g[i]-fixed[i];
    V u(q),v=fixed,delta(q),threshold(q);
    std::vector<double> sorted(q);
    for(int iter=0;iter<2000;++iter) {
        for(int i=0;i<q;++i)delta[i]=v[i]-u[i];
        V w=project(basis,delta);
        double upper=0;
        for(int i=0;i<q;++i) {
            w[i]+=fixed[i];
            upper=std::max(upper,std::abs(w[i]));
            threshold[i]=w[i]+u[i];
            sorted[i]=std::abs(threshold[i]);
        }
        if(upper<R-1.e-7) return 1;
        std::sort(sorted.begin(),sorted.end(),std::greater<double>());
        double sum=0,level=0;
        for(int i=0;i<q;++i) {
            sum+=sorted[i];
            const double h=(sum-1)/(i+1);
            if(i+1==q || h>=sorted[i+1]) {level=std::max(0.,h);break;}
        }
        for(int i=0;i<q;++i) {
            const double r=std::abs(threshold[i]);
            v[i]=(r>level ? threshold[i]*(level/r) : threshold[i]);
            u[i]=threshold[i]-v[i];
        }
        V y=project(basis,u);
        double norm=0;
        for(int i=0;i<q;++i){y[i]=u[i]-y[i];norm+=std::abs(y[i]);}
        if(norm>1.e-10 && std::real(dot(y,g))>(R+1.e-7)*norm) return -1;
    }
    return 0;
}
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    const int n=std::stoi(argv[1]),s=std::stoi(argv[2]),m=std::stoi(argv[3]),trials=std::stoi(argv[4]);
    if(!(s>0&&s<=m&&m<n&&n<=512&&trials>0&&trials<=100000))return 2;
    std::mt19937_64 rng(0x54149214ULL);
    int wins=0,losses=0;
    for(int t=0;t<trials;++t) {
        int z=trial(n,s,m,rng);
        wins+=z>0;losses+=z<0;
    }
    std::cout<<n<<' '<<s<<' '<<m<<" samples "<<trials<<" floating-point margin witnesses success "<<wins
             <<" failure "<<losses<<" undecided "<<trials-wins-losses<<'\n';
}
