#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Clock=std::chrono::steady_clock;
constexpr int words=16;
constexpr int cap=64*words;
using Bits=std::array<uint64_t,words>;
void add(Bits& v,int x){ v[x/64]|=uint64_t(1)<<(x%64); }
bool has(const Bits& v,int x){ return (v[x/64]>>(x%64))&1U; }
int count(const Bits& v,int length){
    int result=0;
    for(int j=0;j<length;++j) result+=__builtin_popcountll(v[j]);
    return result;
}
template<typename Func> void cells(const Bits& mask,int length,Func f){
    for(int j=0;j<length;++j) {
        uint64_t word=mask[j];
        while(word){
            int bit=__builtin_ctzll(word);
            f(64*j+bit);
            word&=word-1;
        }
    }
}
struct Rectangle{
    uint32_t rows,cols;
    Bits cells;
};
class Instance {
public:
    explicit Instance(std::istream& input){
        input>>n>>m;
        if(!input || n<1 || n>31 || m<1 || m>31) throw std::runtime_error("Invalid matrix size");
        length=(n*m+63)/64;
        const uint32_t full=(uint32_t(1)<<m)-1;
        zeros.resize(n);
        for(int i=0;i<n;++i){
            uint32_t v; input>>v;
            if(!input || v>full) throw std::runtime_error("Invalid matrix row");
            zeros[i]=full^v;
            for(int j=0;j<m;++j) if ((zeros[i]>>j)&1U) add(target,i*m+j);
        }
        int k;input>>k;
        for(int i=0;i<k;++i){
            uint32_t a,b;input>>a>>b;
            if(!input || a==0 || b==0) throw std::runtime_error("Empty seed rectangle");
            uint32_t expanded=full;
            for(int p=0;p<n;++p)
                if ((a>>p)&1U) expanded&=zeros[p];
            if((expanded&b)!=b) throw std::runtime_error("Seed rectangle covers a one");
            source.push_back(expanded);
        }
        std::unordered_set<uint32_t> masks{full};
        for(uint32_t z:zeros){
            std::vector<uint32_t> before(masks.begin(),masks.end());
            for (uint32_t old : before) {
                const uint32_t common = old & z;
                if (__builtin_popcount(common) >= 7) masks.insert(common);
            }
            if(masks.size()>2400000) throw std::runtime_error("The catalog exceeds the configured memory limit");
        }
        masks.erase(full);
        std::vector<uint32_t> ordered(masks.begin(),masks.end());
        std::sort(ordered.begin(),ordered.end());
        for(uint32_t col:ordered){
            Rectangle box{0,col,{}};
            for(int p=0;p<n;++p)
                if((zeros[p]&col)==col){
                    box.rows|=uint32_t(1)<<p;
                    uint32_t bits=col;
                    while(bits){
                        const int l=__builtin_ctz(bits);
                        add(box.cells,p*m+l);
                        bits&=bits-1;
                    }
                }
            const int area = __builtin_popcount(box.rows) * __builtin_popcount(box.cols);
            if (area >= 48 || std::find(source.begin(), source.end(), col) != source.end()) {
                const int id=int(boxes.size());
                index.emplace(col,id);
                cells(box.cells,length,[&](int x){byCell[x].push_back(id);});
                boxes.push_back(box);
            }
        }
        for(auto col:source) seed.push_back(index.at(col));
        Bits covered{};
        for(int id:seed) for(int j=0;j<length;++j) covered[j]|=boxes[id].cells[j];
        if(covered!=target) throw std::runtime_error("Seed rectangles miss zeros");
    }
    void write(const std::vector<int>& selected,const std::string& name) const {
        Bits result{};
        std::ofstream out(name);
        out<<'[';
        for(size_t j=0;j<selected.size();++j){
            const auto& box=boxes[selected[j]];
            if(j)out<<", ";
            out<<'['<<box.rows<<", "<<box.cols<<']';
            for(int u=0;u<length;++u) result[u]|=box.cells[u];
        }
        out<<"]\n";
        if(!out || result!=target) throw std::runtime_error("Invalid output cover");
    }
    int n,m,length;
    Bits target{};
    std::vector<uint32_t> zeros,source;
    std::vector<int> seed;
    std::vector<Rectangle> boxes;
    std::unordered_map<uint32_t,int> index;
    std::array<std::vector<int>,cap> byCell;
};

class Search {
public:
    Search(const Instance& matrix,int budget,std::mt19937& random)
        : data(matrix), k(budget), rng(random), active(matrix.boxes.size(),false),
          tabu(matrix.boxes.size(),0), chosen(budget), unique(budget), weightedLoss(budget) {}

    void start(const std::vector<int>& basis,int step){
        std::fill(active.begin(),active.end(),false);
        std::fill(tabu.begin(),tabu.end(),0);
        freq.fill(0);
        heat.fill(0);
        if(int(basis.size())<k)throw std::runtime_error("Invalid budget");
        auto order=basis;
        std::shuffle(order.begin(),order.end(),rng);
        std::copy_n(order.begin(),k,chosen.begin());
        for(int id:chosen) {
            active[id]=true;
            cells(data.boxes[id].cells,data.length,[&](int x){++freq[x];});
        }
        for(int j=0;j<cap;++j) if(!freq[j] && has(data.target,j)) heat[j]=step%3;
    }

    int swap(int step){
        Bits missing{},warm{},hot{};
        std::vector<int> missingList;
        cells(data.target,data.length,[&](int x){
            if(freq[x]==0){ add(missing,x); missingList.push_back(x); }
            if(heat[x]>=2)add(warm,x);
            if(heat[x]>=5)add(hot,x);
        });
        if(missingList.empty())return 0;
        if(step%9==0) for(int x:missingList) heat[x]=std::min(heat[x]+1,10);
        if(step%91==0) for(int& x:heat) if(x>0 && (rng()%5)==0)--x;
        auto weighted=[&](const Bits& a) {
            int n=0;
            for(int j=0;j<data.length;++j)
                n+=4*__builtin_popcountll(a[j])+2*__builtin_popcountll(a[j]&warm[j])
                    +4*__builtin_popcountll(a[j]&hot[j]);
            return n;
        };
        for(int i=0;i<k;++i){
            unique[i]={};
            cells(data.boxes[chosen[i]].cells,data.length,[&](int x){ if(freq[x]==1) add(unique[i],x); });
            weightedLoss[i]=weighted(unique[i]);
        }
        int anchor=missingList[rng()%missingList.size()];
        if(step%3==0) {
            const int a=missingList[rng()%missingList.size()];
            const int b=missingList[rng()%missingList.size()];
            if(heat[a]>heat[anchor])anchor=a;
            if(heat[b]>heat[anchor])anchor=b;
        }
        const auto& options=data.byCell[anchor];
        std::vector<int> order(k);
        std::iota(order.begin(),order.end(),0);
        std::shuffle(order.begin(),order.end(),rng);
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return weightedLoss[a]<weightedLoss[b];});
        int value=std::numeric_limits<int>::min(), selected=-1, exchanged=-1,ties=0;
        int randomSlot=rng()%k;
        const int n=std::min(1300,int(options.size()));
        for(int position:{order[0],order[1],randomSlot}){
            Bits needed;
            for(int j=0;j<data.length;++j)needed[j]=missing[j]|unique[position][j];
            size_t start=rng()%options.size();
            for(int t=0;t<n;++t){
                int next=options[(start+t)%options.size()];
                if(active[next] || tabu[next]>step) continue;
                int score=-weightedLoss[position];
                const auto& b=data.boxes[next].cells;
                for(int j=0;j<data.length;++j){
                    auto intersection=needed[j]&b[j];
                    score+=4*__builtin_popcountll(intersection)
                        +2*__builtin_popcountll(intersection&warm[j])
                        +4*__builtin_popcountll(intersection&hot[j]);
                }
                if(score>value){value=score;selected=next;exchanged=position;ties=1;}
                else if(score==value && rng()%++ties==0){selected=next;exchanged=position;}
            }
        }
        if(selected<0){ std::fill(tabu.begin(),tabu.end(),0); return int(missingList.size());}
        const int previous=chosen[exchanged];
        active[previous]=false;
        active[selected]=true;
        tabu[previous]=step+13+rng()%31;
        chosen[exchanged]=selected;
        cells(data.boxes[previous].cells,data.length,[&](int x){--freq[x];});
        cells(data.boxes[selected].cells,data.length,[&](int x){++freq[x];});
        int notCovered=0;
        cells(data.target,data.length,[&](int x){notCovered+=freq[x]==0;});
        return notCovered;
    }
    const Instance& data;
    const int k;
    std::mt19937& rng;
    std::vector<bool> active;
    std::vector<int> tabu,chosen;
    std::vector<Bits> unique;
    std::vector<int> weightedLoss;
    std::array<int,cap> freq{},heat{};
};

int main(int argc,char** argv) try {
    if(argc!=6)return 2;
    const int k=std::stoi(argv[3]), seconds=std::stoi(argv[4]);
    std::mt19937 rng(std::stoul(argv[5]));
    std::ifstream in(argv[1]);
    Instance data(in);
    if(k<2 || k>int(data.seed.size()) || seconds<1)return 3;
    std::cout<<"Catalog "<<data.boxes.size()<<" maximal rectangles"<<std::endl;
    Search search(data,k,rng);
    search.start(data.seed,0);
    int best=1000,last=0,move=1;
    std::vector<int> bestChoice;
    const auto ending=Clock::now()+std::chrono::seconds(seconds);
    for(;Clock::now()<ending && best!=0;++move){
        auto misses=search.swap(move);
        if(misses<best){
            best=misses;bestChoice=search.chosen;last=move;
            if(best<=8)std::cout<<k<<" rectangles, "<<best<<" uncovered at move "<<move<<std::endl;
        }
        if(move-last>5000){
            auto basis=bestChoice;
            if((move/5000)%4==0)basis=data.seed;
            else {
                const int count=2+rng()%5;
                for(int i=0;i<count;++i){
                    int position=rng()%basis.size();
                    int fresh=rng()%data.boxes.size();
                    if(std::find(basis.begin(),basis.end(),fresh)==basis.end())basis[position]=fresh;
                }
            }
            search.start(basis,move);
            last=move;
        }
    }
    std::cout<<"Budget "<<k<<", best missing "<<best<<", moves "<<move-1<<std::endl;
    if (best != 0) {
        std::ofstream near(argv[2] + std::string(".near"));
        for (int id : bestChoice) {
            near << data.boxes[id].rows << ' ' << data.boxes[id].cols << '\n';
        }
        return 1;
    }
    data.write(bestChoice,argv[2]);
    return 0;
}
catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
