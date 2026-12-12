#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>

constexpr int width=128, R=32, labels=48;
using Map=std::array<int,width>;
using Triple=std::array<int,3>;
int sign(int e, int t){return e^((t>>2)&1);}
int parity(int bits){return __builtin_parity(bits);}
int feedback(int tap, int phase, int label, int t) {
    int upper=0;
    for(int k=1;k<=5;++k) upper=(upper<<1)|sign(phase,t+k);
    int affine=label/3;
    int slope=std::array<int,3>{0,1,3}[label%3];
    return sign(phase,t+6)^parity(tap&upper)^(affine&1)
      ^parity((affine>>1)&(t&7))^parity(slope&(t>>3));
}
Map table(int tap, int phase, int label) {
    Map a;
    for(int x=0;x<width;++x){
        int y=x;
        for(int t=0;t<R;++t) {
            int e=sign(phase,t), c=y>>6, head=(y>>5)&1;
            int up=head==e?32*c+(y&31):32*(1-e)+31*c;
            y=2*up+(feedback(tap,phase,label,t)^parity(tap&up));
        }
        a[x]=y;
    }
    return a;
}
std::vector<int> image(Map const& a){
    std::vector<int> out;
    for(int y:a) if(out.empty() || out.back()!=y) out.push_back(y);
    return out;
}
Triple push(Triple points,Map const& t){
    for(int& point:points) point=t[point];
    return points;
}
int rank(Triple points){
    return 1+(points[0]!=points[1])+(points[1]!=points[2]);
}
int flip(int label){
    return 3*((label/3)^1)+label%3;
}
int rank3word(std::vector<int> points,Map const& next,Map const& last){
    for(int& y:points) y=last[next[y]];
    points.erase(std::unique(points.begin(),points.end()),points.end());
    return points.size();
}
void printcase(const char* which,int tap,int i,int j,int k,
    Triple points, Triple mid, Triple end){
    std::printf("%s tap=%d labels=%d,%d,%d trajectories=(%d,%d,%d)->(%d,%d,%d)->(%d,%d,%d)\n",
      which,tap,i,j,k,points[0],points[1],points[2],mid[0],mid[1],mid[2],end[0],end[1],end[2]);
}
int main(){
    bool restoration=false, creation=false;
    for(int tap=0;tap<64;++tap){
        std::array<Map,labels> maps[2];
        std::vector<int> output[2][labels];
        for(int e=0;e<2;++e)for(int label=0;label<labels;++label){
            maps[e][label]=table(tap,e,label);
            output[e][label]=image(maps[e][label]);
        }
        for(int i=0;i<labels;++i) if(output[0][i].size()==3){
            Triple points;
            std::copy_n(output[0][i].begin(),3,points.begin());
            for(int j=0;j<labels;j+=3) if(output[1][j].size()>3){
                auto mid=push(points,maps[1][j]), virt=push(points,maps[1][j+2]);
                for(int k=0;k<labels;++k) if(output[0][k].size()==3){
                    auto end=push(mid,maps[0][k]), virtend=push(virt,maps[0][k]);
                    if(!restoration && rank(end)==3 && ((points[2]>>4)&1)==0){
                        printcase("bad second-head restoration",tap,i,j,k,points,mid,end);
                        printcase("virtual",tap,i,j,k,points,virt,virtend);
                        restoration=true;
                    }
                    if(!creation && rank(end)<3 && rank(virtend)==3){
                        printcase("positive flag creation",tap,i,j,k,points,mid,end);
                        printcase("virtual",tap,i,j,k,points,virt,virtend);
                        creation=true;
                    }
                }
            }
        }
        bool both=false;
        for(int i=1;i<labels&&!both;++i) if(i%3)
            for(int j=0;j<labels&&!both;++j)
                for(int k=1;k<labels&&!both;++k) if(k%3){
                    int r=rank3word(output[0][i],maps[1][j],maps[0][k]);
                    int rflip=rank3word(output[0][flip(i)],maps[1][flip(j)],maps[0][flip(k)]);
                    if(std::min(r,rflip)>=3){
                        std::printf("both colours tap=%d labels=%d,%d,%d ranks=%d,%d\n",tap,i,j,k,r,rflip);
                        both=true;
                    }
                }
    }
}
