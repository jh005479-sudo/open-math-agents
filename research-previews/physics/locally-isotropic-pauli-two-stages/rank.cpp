// Independent face criterion: intersect two ray supports only when their common
// active inequalities have codimension two. Five prime fields certify rank over Q.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using V=std::array<int64_t,16>;
struct R{ V x; uint32_t active; };
void verify(bool ok) { if(!ok) throw std::logic_error("incorrect arithmetic or unexpected cone"); }
bool prime(int64_t p) { if(p<2)return false; for(int64_t j=2;j*j<=p;j++)if(p%j==0)return false;return true; }
bool rank_test(const std::vector<V>& H,uint32_t active,int n) {
 const int target=n-2;
 if(std::popcount(active)<target)return false;
 constexpr int64_t P[]={1000000007,1000000009,998244353,1004535809,1000003};
 // Product > 10^41; each target-minor has magnitude <= (81 sqrt(14))^14 < 10^35.
 for(auto p:P) {
  std::array<V,32> e{};int m=0;
  for(int i=0;i<(int)H.size();i++)if((active>>i)&1u)e[m++]=H[i];
  int r=0;
  for(int c=0;c<n && r<m;c++) {
   int i=r;while(i<m && e[i][c]==0)i++;
   if(i==m)continue;
   std::swap(e[i],e[r]);
   for(int j=r+1;j<m;j++)if(e[j][c]) {
    auto q=e[j][c];
    for(int h=c+1;h<n;h++)e[j][h]=(e[j][h]*e[r][c]-q*e[r][h])%p;
    e[j][c]=0;
   }
   if(++r==target)return true;
  }
 }
 return false;
}
std::set<V> generate(int qubits,bool reverse) {
 int n=1<<qubits;
 std::vector<V> constraints;
 std::vector<R> rays;
 uint32_t mask=(1u<<n)-1;
 for(int j=0;j<n;j++){V e{};e[j]=1;constraints.push_back(e);rays.push_back({e,mask^(1u<<j)});}
 for(int k=0;k<n;k++){
  int s=reverse?(n-1-k):k;V g{};
  for(int t=0;t<n;t++){
   int a=1;for(int i=0;i<qubits;i++)if((s>>i)&1)a*=((t>>i)&1)?3:-1;g[t]=a;
  }
  std::vector<R> next;std::vector<int> neg,pos;std::vector<int64_t> value;
  for(int i=0;i<(int)rays.size();i++){
   auto [x,c]=rays[i];for(auto a:x)verify(a>=0 && a<1000000);
   auto v=std::inner_product(x.begin(),x.end(),g.begin(),int64_t(0));value.push_back(v);
   if(v<0)neg.push_back(i);else{if(v>0)pos.push_back(i);next.push_back({x,c | (v==0?1u<<(n+k):0u)});}
  }
  std::map<uint32_t,bool> cached;
  for(int i:pos)for(int j:neg){
   uint32_t active=rays[i].active&rays[j].active;if(std::popcount(active)<n-2)continue;
   auto [it,fresh]=cached.try_emplace(active);if(fresh)it->second=rank_test(constraints,active,n);if(!it->second)continue;
   V v{};int64_t g=0;for(int a=0;a<n;a++){v[a]=value[i]*rays[j].x[a]-value[j]*rays[i].x[a];g=std::gcd(g,v[a]);}
   verify(g>0);for(auto& f:v)f/=g;
   next.push_back({v,active|(1u<<(n+k))});
  }
  constraints.push_back(g);rays.swap(next);
 }
 std::set<V> result;
 for(auto r:rays) {
  verify(result.insert(r.x).second);
  for(auto t:constraints)verify(std::inner_product(t.begin(),t.end(),r.x.begin(),int64_t(0))>=0);
 }
 return result;
}
int main() {
 for(auto p:{1000000007,1000000009,998244353,1004535809,1000003})verify(prime(p));
 for(int n:{3,4}){
  auto a=generate(n,true),b=generate(n,false);verify(a==b);
  verify(a.size()==(n==3?24u:2818u));
  std::cout<<n<<" qubits, "<<a.size()<<" identical primitive rays with both cut orders.\n";
  for(auto v:a){std::cout<<"ray";for(int i=0;i<(1<<n);i++)std::cout<<" "<<v[i];std::cout<<"\n";}
 }
}
