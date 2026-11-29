#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>

struct Gate { int op, a, b; };
constexpr int inputs = 8, size = 15;
using Circuit = std::array<Gate,size>;
using Mask = std::uint32_t;

constexpr std::array<std::array<int,2>,15> edges{{
  {0,3},{0,4},{0,5},{0,7},{1,3},{1,4},{1,6},{2,5},{2,6},{2,7},
  {3,5},{4,6},{4,7},{5,7},{6,7}
}};
constexpr std::array<int,9> maximalFalse{136,130,96,72,65,48,34,28,7};
constexpr Mask target = (1 << edges.size())-1;

std::array<Mask,inputs> inputTables() {
  std::array<Mask,inputs> table{};
  int row = 0;
  auto add = [&](int mask) {
    for (int i=0;i<inputs;++i)
      if ((mask >> i)&1) table[i] |= 1u << row;
    ++row;
  };
  for (auto [a,b] : edges) add((1<<a)|(1<<b));
  for (auto mask : maximalFalse) add(mask);
  return table;
}
const auto literals = inputTables();

int score(const Circuit &C, int penalty) {
  std::array<Mask,inputs+size> vals{};
  std::copy(literals.begin(),literals.end(),vals.begin());
  for (int i=0; i<size; ++i) {
    auto [op,a,b] = C[i];
    vals[inputs+i] = op ? vals[a] | vals[b] : vals[a] & vals[b];
  }
  const auto actual = vals.back();
  return __builtin_popcount(target & ~actual) + penalty*__builtin_popcount(actual & ~target);
}

using Seed = std::array<Gate,size+1>;
constexpr std::array<Seed,2> seeds{{
  {{
    {1,0,2},{1,4,7},{1,2,9},{1,0,1},{1,3,8},{1,1,10},{1,3,4},{1,4,5},{1,8,15},
    {0,11,14},{0,6,13},{0,12,5},{0,16,7},{1,17,18},{1,21,19},{1,22,20}
  }},
  {{
    {1,2,4},{1,0,1},{1,3,4},{1,0,2},{1,11,3},{1,8,1},{1,0,5},{1,8,6},{1,14,15},
    {0,9,10},{0,5,12},{0,6,13},{0,7,16},{1,17,18},{1,19,20},{1,21,22}
  }}
}};

Circuit omit(const Seed &S, int pos, int alias) {
  Circuit C{};
  auto map = [&](int x) {
    if (x==pos+inputs) x=alias;
    return x-(x>pos+inputs);
  };
  for (int i=0; i<size; ++i) {
    auto G=S[i+(i>=pos)];
    C[i]={G.op,map(G.a),map(G.b)};
  }
  return C;
}

int main() {
  std::mt19937 rng(59565);
  int globalBest=100;
  for (int restart=0;restart<350;++restart) {
    int pos=rng()%size;
    int alias=rng()%(pos+inputs);
    Circuit work=omit(seeds[restart%seeds.size()],pos,alias);
    int penalty=1+restart%3;
    int err=score(work,penalty);
    for (int step=0;step<90000;++step) {
      int i=rng()%size;
      int j=rng()%size;
      Gate orig=work[i], second=work[j];
      int field=rng()%5;
      auto mutate = [&](int k,int m) {
        auto &G=work[k]; auto lim=k+inputs;
        if (m==0 || m==4) G.op ^= 1;
        if (m==1 || m>=3) G.a=rng()%lim;
        if (m==2 || m>=3) G.b=rng()%lim;
      };
      mutate(i,field);
      if (i!=j && rng()%8==0) mutate(j,rng()%5);
      int next=score(work,penalty);
      if (next==0) {
        for (auto [op,a,b] : work) std::cout << (op ? "or" : "and") << " " << a << " " << b << "\n";
        return 0;
      }
      if (next<globalBest) {
        globalBest=next;
        std::cerr<<"best "<<globalBest<<" restart "<<restart<<" step "<<step<<"\n";
      }
      double temp=1.1*(1.0-(step%45000)/45000.0)+0.08;
      if (next<=err || (next<err+10 && std::generate_canonical<double,20>(rng)<std::exp((err-next)/temp)))
        err=next;
      else {
        work[i]=orig;
        work[j]=second;
      }
    }
  }
  std::cout << "No exact witness. Best weighted error " << globalBest << "\n";
}
