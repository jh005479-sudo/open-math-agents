#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Bits = std::vector<Word>;
using Rows = std::vector<Bits>;

struct Search {
    int n, target, cap, offset, words;
    std::uint64_t tested = 0, winners = 0;
    std::vector<int> first;
    Search(int budget, int end, int maximum)
        : n(budget), target(end), cap(maximum), offset((budget*maximum+127)/64*64),
          words((offset+budget*maximum+end+191)/64) {}
    Rows blank() const { return Rows(n+1, Bits(words)); }
    void insert(Bits& bits, int x) const {
        int i=x+offset;
        bits[i/64] |= Word(1) << (i%64);
    }
    Word window(const Bits& row, int x) const {
        int i=x+offset, j=i/64, s=i%64;
        Word left=row[j] >> s;
        return s==0 ? left : left | (row[j+1] << (64-s));
    }
    void add_weight(const Rows& base, Rows& result, int w) const {
        // The cost-s layer contains its base layer and either sign of w
        // added to the already computed cost-(s-1) layer.
        result[0]=base[0];
        for (int s=1; s<=n; ++s) {
            int lo=(offset-s*w)/64, hi=(offset+s*w)/64;
            std::fill(result[s].begin(),result[s].end(),0);
            for(int j=lo;j<=hi;++j) {
                int x=64*j-offset;
                Word neg=0,pos=0;
                if(x-w>=-(s-1)*w-63) neg=window(result[s-1],x-w);
                if(x+w<=(s-1)*w) pos=window(result[s-1],x+w);
                result[s][j]=base[s][j] | neg | pos;
            }
        }
    }
    bool covers(const Rows& triple,int w) const {
        for (int x=0; x<=target; x+=64) {
            int cnt=std::min(64,target+1-x);
            Word need=cnt==64 ? ~Word(0) : (Word(1)<<cnt)-1;
            Word bits=window(triple[n],x);
            for(int z=1;z<=n && (bits&need)!=need;++z) {
                bits |= window(triple[n-z],x-z*w) | window(triple[n-z],x+z*w);
            }
            if((bits&need)!=need) return false;
        }
        return true;
    }
    void run(int amin,int amax) {
        Rows zero=blank(), one=blank(), two=blank(), three=blank();
        for(auto& row:zero) insert(row,0);
        for(int a=amin;a<=amax;++a) {
            add_weight(zero,one,a);
            for(int b=a;b<=cap;++b) {
                add_weight(one,two,b);
                for(int c=b;c<=cap;++c) {
                    add_weight(two,three,c);
                    for(int d=c;d<=cap;++d) {
                        ++tested;
                        if(covers(three,d)) {
                            ++winners;
                            if(first.empty())first={a,b,c,d};
                        }
                    }
                }
            }
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=4 && argc!=6)return 1;
    int n=std::atoi(argv[1]),target=std::atoi(argv[2]),cap=std::atoi(argv[3]);
    if(n<1||n>10||cap<4||cap>1600||target<1||target>3000)return 2;
    int amin=argc==6 ? std::atoi(argv[4]) : 0;
    int amax=argc==6 ? std::atoi(argv[5]) : cap;
    if(amin<0||amin>amax||amax>cap)return 3;
    Search s(n,target,cap);s.run(amin,amax);
    std::cout<<"n "<<n<<" target "<<target<<" cap "<<cap<<" tested "<<s.tested<<" winners "<<s.winners;
    for(auto a:s.first)std::cout<<" "<<a;
    std::cout<<"\n";
}
