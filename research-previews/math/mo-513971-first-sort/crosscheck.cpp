#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

template<unsigned n> struct Check {
    static constexpr unsigned words = 1u << n;
    using Row = unsigned char;
    using Matrix = std::array<Row,n>;
    using Partition = std::vector<unsigned>;
    struct State {
        std::array<int,words> next{};
        std::array<Row,words> rename{};
        bool identity = true;
    };
    std::vector<State> table;
    std::array<std::uint64_t,32> counts{};
    static constexpr unsigned fact[] = {1,1,2,6,24,120,720};

    void initialize() {
        std::map<Partition,int> lookup;
        std::vector<Partition> parts;
        auto intern = [&](const Partition& part) {
            auto [it, fresh] = lookup.emplace(part, int(parts.size()));
            if (fresh) parts.push_back(part);
            return it->second;
        };
        intern(Partition{words - 1});
        for (std::size_t s=0;s<parts.size();++s) {
            Partition p = parts[s];
            State state;
            for (unsigned w=0;w<words;++w) {
                Partition refined;
                unsigned reordered=0;
                for(unsigned block:p) {
                    if (block & ~w) refined.push_back(block & ~w);
                    if (block & w) refined.push_back(block & w);
                    for (unsigned bit=words/2;bit;bit/=2)
                        if (block & bit) reordered=2*reordered+bool(w & bit);
                }
                state.rename[w]=reordered;
                state.identity &= (reordered==w);
                state.next[w]=intern(refined);
            }
            table.push_back(state);
        }
    }
    void record(Matrix a, unsigned weight) {
        for(unsigned t=1;t+1<counts.size();t+=2) {
            unsigned s=0;
            for(Row row:a) s=table[s].next[row];
            if(table[s].identity) { counts[t]+=weight; return; }
            for(Row& row:a) row=table[s].rename[row];
            if(std::is_sorted(a.begin(),a.end())) { counts[t+1]+=weight; return; }
            std::sort(a.begin(),a.end());
        }
        std::abort();
    }
    void run() {
        initialize();
        Matrix a{};
        if constexpr (n<=5) {
            // Every ordered matrix is visited here, including all duplicate-row cases.
            for(std::uint64_t bits=0;bits<(std::uint64_t(1)<<(n*n));++bits) {
                for(unsigned i=0;i<n;++i) a[i]=(bits>>(n*i))%(1u<<n);
                Matrix sorted=a;
                std::sort(sorted.begin(),sorted.end());
                record(sorted,1);
            }
        } else {
            // Enumerate row multisets as strictly increasing stars-and-bars positions.
            std::array<unsigned,n> bars{};
            for(unsigned i=0;i<n;++i) bars[i]=i;
            for(;;) {
                for(unsigned i=0;i<n;++i) a[i]=bars[i]-i;
                unsigned denom=1;
                for(unsigned i=0;i<n;) {
                    unsigned j=i+1;
                    while(j<n && a[j]==a[i]) ++j;
                    denom*=fact[j-i];
                    i=j;
                }
                record(a,fact[n]/denom);
                int last=int(n)-1;
                while(last>=0 && bars[last]==words-1+unsigned(last)) --last;
                if(last<0) break;
                ++bars[last];
                for(unsigned j=last+1;j<n;++j) bars[j]=bars[j-1]+1;
            }
        }
        for(unsigned t=1;t<counts.size();++t)
            if(counts[t]) std::cout<<n<<" "<<t<<" "<<counts[t]<<std::endl;
    }
};
int main() { Check<3>().run(); Check<4>().run(); Check<5>().run(); Check<6>().run(); }
