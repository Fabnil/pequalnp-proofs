#include <algorithm>
#include <cassert>
#include <cstdio>
#include <tuple>
#include <vector>

using Map=std::vector<int>;
using Pair=std::pair<int,int>;
struct Packet { int word; Map f[2]; std::vector<int> stable; };

int parity(int x){return __builtin_parity(x);}
int step(int x,int w,int e,int j,int taps){
    int n=1<<w, a=n>>1;
    int c=x>>w, h=(x/a)&1;
    int upper=(h==e) ? a*c+(x&(a-1)) : a*(1-e)+(a-1)*c;
    return 2*upper+(j^parity(taps&upper));
}
Packet table(int w,int size,int sign,int taps,int word){
    Packet p; p.word=word;
    for(int q=0;q<2;++q)
        for(int x=0;x<(2<<w);++x){
            int y=x;
            for(int t=0;t<size;++t)
                y=step(y,w,parity(t&sign),q^parity(t&word)^(word>=size),taps);
            p.f[q].push_back(y);
        }
    for(int x=0;x<(2<<w);++x){
        int y=p.f[1][x];
        if(p.f[0][x]==x && p.f[0][y]==x && p.f[1][y]==y)p.stable.push_back(x);
    }
    return p;
}
bool stable(Packet const& p,int x){
    int y=p.f[1][x];
    return p.f[0][x]==x && p.f[0][y]==x && p.f[1][y]==y;
}

int main(){
    for(int w=2;w<=7;++w)for(int size:{2,4,8,16,32})for(int sign=0;sign<size;++sign)
        for(int taps=0;taps<(1<<w);++taps){
            std::vector<Packet> maps;
            for(int word=0;word<2*size;++word){
                auto p=table(w,size,sign,taps,word);
                if(p.stable.size()>1)maps.push_back(std::move(p));
            }
            for(auto const& f:maps)for(int d:f.stable)for(int z:f.stable)if(d!=z){
                for(int a=0;a<(2<<w);++a){
                    if(d<z ? !(d<a&&a<z) : !(z<a&&a<d))continue;
                    if(f.f[0][a]!=a||f.f[1][a]!=f.f[1][d])continue;
                    for(auto const& h:maps){
                        int b=h.f[0][d],y=h.f[0][z];
                        if(b==y||h.f[0][a]!=y||!stable(h,b)||!stable(h,y))continue;
                        for(auto const& g:maps){
                            int p=g.f[0][b],u=g.f[0][y];
                            if(!stable(g,p)||!stable(g,u)||f.f[0][p]!=a||f.f[0][u]!=z)continue;
                            std::printf("w=%d size=%d sign=%d taps=%d pre=%d scan=%d latch=%d\n",
                                        w,size,sign,taps,g.word,f.word,h.word);
                            std::printf("scan d=%d,a=%d,z=%d; latch d=%d,z=%d; pre a=%d,z=%d\n",
                                        d,a,z,b,y,p,u);
                            return 0;
                        }
                    }
                }
            }
            if(taps+1==(1<<w) && sign+1==size)std::printf("tested w=%d size=%d\n",w,size);
        }
}
