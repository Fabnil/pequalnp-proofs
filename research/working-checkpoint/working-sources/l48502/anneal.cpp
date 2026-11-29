#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

struct Gate { int op, left, right; };
using Circuit = std::vector<Gate>;
using Mask = std::uint64_t;

constexpr Mask goal = 18368189228885534848ULL;
std::array<Mask,6> rows{};
Mask target, positive, negative;
std::mt19937 rng(48502);

void initialize() {
  int test = 0;
  for (int row = 0; row < 64; ++row) {
    const bool expected = (goal >> row) & 1;
    bool extreme = true;
    for (int i = 0; i < 6; ++i)
      if (expected == bool(row >> i & 1) &&
          expected == bool(goal >> (row ^ (1 << i)) & 1)) extreme = false;
    if (!extreme) continue;
    for (int i = 0; i < 6; ++i)
      if (row >> i & 1) rows[i] |= Mask(1) << test;
    if (expected) positive |= Mask(1) << test;
    else negative |= Mask(1) << test;
    ++test;
  }
  target = positive;
}

int score(const Circuit &C, int penalty) {
  Mask values[80];
  std::copy(rows.begin(), rows.end(), values);
  for (int i = 0; i < int(C.size()); ++i) {
    auto [op,a,b] = C[i];
    values[6+i] = op ? values[a] | values[b] : values[a] & values[b];
  }
  const auto w = values[5+C.size()];
  return __builtin_popcountll(positive & ~w) + penalty * __builtin_popcountll(negative & w);
}

Circuit drop(const Circuit &C, int ix, int replacement) {
  Circuit reduced;
  reduced.reserve(C.size()-1);
  auto remap = [&](int w) {
    return w < ix+6 ? w : w == ix+6 ? replacement : w-1;
  };
  for (int j=0;j<int(C.size());++j) {
    if (j==ix) continue;
    const auto [op,a,b] = C[j];
    reduced.push_back({op,remap(a),remap(b)});
  }
  return reduced;
}

Circuit nearby(Circuit C, int limit, int penalty) {
  while (int(C.size()) > limit) {
    std::vector<std::pair<int,Circuit>> choices;
    int best = 1000;
    for (int ix=0;ix<int(C.size())-1;++ix) {
      for (int replacement = 0; replacement<ix+6; ++replacement) {
        Circuit transformed = drop(C, ix, replacement);
        int cost = score(transformed, penalty);
        if (cost < best) best = cost;
        if (cost <= best+1) choices.emplace_back(cost,std::move(transformed));
      }
    }
    std::vector<int> good;
    for (int k=0;k<int(choices.size());++k)
      if (choices[k].first <= best+int(rng()%3==0)) good.push_back(k);
    C = std::move(choices[good[rng()%good.size()]].second);
  }
  return C;
}

void emit(const Circuit &C, int error) {
  std::cout<<"size "<<C.size()<<" error "<<error;
  for (auto [op,a,b] : C) std::cout<<' '<<op<<' '<<a<<' '<<b;
  std::cout<<std::endl;
}

int main(int argc,char **argv) {
  initialize();
  int limit = argc > 1 ? std::atoi(argv[1]) : 13;
  int duration = argc > 2 ? std::atoi(argv[2]) : 70;
  std::vector<Circuit> seeds;
  int n;
  while (std::cin>>n) {
    Circuit C(n);
    for (auto &[op,a,b]:C) std::cin>>op>>a>>b;
    if (score(C,1)==0) seeds.push_back(std::move(C));
  }
  if (seeds.empty()) return 2;
  const auto stop = std::chrono::steady_clock::now()+std::chrono::seconds(duration);
  int best=1000, penalty=1;
  std::vector<Circuit> elite;
  auto change=[](Circuit &C,int slot,int type) {
    auto &[op,a,b]=C[slot];
    if (type==0||type==4) op^=1;
    if (type==1||type>=3) a=rng()%(slot+6);
    if (type==2||type>=3) b=rng()%(slot+6);
  };
  for (int trial=0;std::chrono::steady_clock::now()<stop;++trial) {
    penalty=1+trial%3;
    Circuit C=(elite.empty()||trial%3==0) ? nearby(seeds[rng()%seeds.size()],limit,penalty) : elite[rng()%elite.size()];
    int prev=score(C,penalty);
    for (int i=0;i<80000;++i) {
      if (prev<best) {
        best=prev;
        elite.clear(); elite.push_back(C); emit(C,best);
      } else if (prev==best && elite.size()<200 && rng()%37==0) {
        elite.push_back(C);
      }
      if (!prev) return 0;
      int g=rng()%limit,h=rng()%limit;
      const auto original=C[g], originalH=C[h];
      change(C,g,rng()%5);
      if (g!=h && rng()%9==0) change(C,h,rng()%5);
      const int next=score(C,penalty);
      const double temp=.10+.95*(1.0-(i%40000)/40000.0);
      if (next<=prev || (next<prev+7 && std::generate_canonical<double,20>(rng)<std::exp((prev-next)/temp))) {
        prev=next;
      } else {
        C[g]=original;
        C[h]=originalH;
      }
    }
  }
}
