#include <array>
#include <cstdio>
#include <vector>

#define main restoration_main
#include "check-alternating-carriers.cpp"
#undef main

int main(){
    int pairmax=0, allmax=0, violations=0, pairv=0, ordinaryv=0;
    std::array<bool,64> ambiguity{};
    for(int tap=0;tap<64;++tap){
        std::array<Map,labels> maps[2];
        std::vector<int> points[2][labels];
        for(int e=0;e<2;++e) for(int j=0;j<labels;++j) {
            maps[e][j]=table(tap,e,j);
            points[e][j]=image(maps[e][j]);
        }
        for(int i=0;i<labels;++i)for(int j=0;j<labels;++j){
            auto a=points[0][i], b=points[0][flip(i)];
            for(int& x:a) x=maps[1][j][x];
            for(int& x:b) x=maps[1][flip(j)][x];
            a.erase(std::unique(a.begin(),a.end()),a.end());
            b.erase(std::unique(b.begin(),b.end()),b.end());
            int hi=std::max(a.size(),b.size()), lo=std::min(a.size(),b.size());
            pairmax=std::max(hi,pairmax);
            if(hi>=4 && lo>=3){
                if(pairv==0) std::printf("first paired violation tap=%d labels %d %d ranks %zu %zu\n",tap,i,j,a.size(),b.size());
                ++pairv;
            }
            for(int k=0;k<labels;++k){
                auto x=a, y=b;
                for(int& v:x)v=maps[0][k][v];
                for(int& v:y)v=maps[0][flip(k)][v];
                x.erase(std::unique(x.begin(),x.end()),x.end());
                y.erase(std::unique(y.begin(),y.end()),y.end());
                hi=std::max(x.size(),y.size()); lo=std::min(x.size(),y.size());
                allmax=std::max(hi,allmax);
                if(lo>=3) {
                    ambiguity[tap]=true;
                    if(i%3 && k%3) ++ordinaryv;
                }
                if(hi>=4 && lo>=3){
                    if(violations==0) std::printf("first triple violation tap=%d labels %d %d %d ranks %zu %zu\n",tap,i,j,k,x.size(),y.size());
                    ++violations;
                }
            }
        }
    }
    std::printf("pairmax %d violations %d, triplemax %d violations %d, ordinary endpoint ambiguities %d; ambiguous taps",pairmax,pairv,allmax,violations,ordinaryv);
    for(int tap=0;tap<64;++tap)if(ambiguity[tap])std::printf(" %d",tap);
    std::putchar('\n');
    return pairmax>4 || pairv!=0;
}
