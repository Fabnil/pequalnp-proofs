#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

struct Wide {
  std::array<std::uint64_t,3> words{};
  Wide(std::uint64_t value = 0) : words{value,0,0} {}
  explicit operator bool() const { return words[0] || words[1] || words[2]; }
  bool operator<(const Wide &other) const { return words < other.words; }
};
Wide singleton(int index) {
  Wide result;
  result.words[index / 64] = std::uint64_t{1} << (index % 64);
  return result;
}
Wide operator | (Wide left, Wide right) {
  for (int i=0;i<3;++i) left.words[i] |= right.words[i];
  return left;
}
Wide operator ^ (Wide left, Wide right) {
  for (int i=0;i<3;++i) left.words[i] ^= right.words[i];
  return left;
}
constexpr std::array<std::array<int,2>,18> edges{{{0,3},{1,3},{0,4},{2,4},{1,5},{2,5},{3,5},{0,6},{1,6},{3,6},{4,6},{5,6},{0,7},{2,7},{3,7},{4,7},{5,7},{6,7}}};
constexpr int target = (1<<edges.size())-1;
using Parts = std::pair<int,int>;
struct Box {int edges, left, right; Wide required;};

int smallCount(int u) { return __builtin_popcount(u); }
int count(Wide x) {
  return __builtin_popcountll(x.words[0]) + __builtin_popcountll(x.words[1]) + __builtin_popcountll(x.words[2]);
}
int largest(Wide x) {
  for (int i=2; i>=0; --i) if (x.words[i]) return 64*i+63-__builtin_clzll(x.words[i]);
  __builtin_unreachable();
}
std::vector<Box> boxes;
std::array<std::vector<int>,18> forEdge;
std::vector<int> masks;
std::array<int,256> maskIndex;
std::vector<std::vector<std::pair<Wide,Parts>>> expansions;
std::map<Wide,int> failures;
std::vector<int> chosen;
std::vector<std::pair<int,Parts>> orPlan;
long long states=0, coverStates=0;

Wide bit(int set) {
  return smallCount(set)>=2 ? singleton(maskIndex[set]) : Wide(0);
}

bool prepareOR(Wide need,int fuel) {
  if (!need) return true;
  if (count(need)>fuel) return false;
  auto fail=failures.find(need);
  if (fail!=failures.end() && fail->second>=fuel) return false;
  int u=largest(need);
  Wide rest=need^ singleton(u);
  for (const auto &[more,parts] : expansions[u]) {
    if (prepareOR(rest|more,fuel-1)) {
      orPlan.emplace_back(masks[u],parts);
      return true;
    }
  }
  failures[need]=fuel;
  return false;
}

bool search(int remain, Wide needed, int fuel, std::set<int> banned) {
  ++states;
  if (!remain) {
    ++coverStates;
    return prepareOR(needed,fuel);
  }
  if (fuel<2+count(needed)) return false;
  int best=0,edge=-1,options=1000;
  int capacities[18]{};
  for (size_t i=0;i<boxes.size();++i) {
    if (banned.count(i) || 2+count(needed|boxes[i].required)>fuel) continue;
    int incidence=remain&boxes[i].edges;
    best=std::max(best,smallCount(incidence));
    for (int e=0;e<18;++e) if ((incidence>>e)&1) ++capacities[e];
  }
  if (!best || 2*((smallCount(remain)+best-1)/best)+count(needed)>fuel) return false;
  for (int e=0;e<18;++e) if (((remain>>e)&1) && capacities[e]<options)
    options=capacities[edge=e];
  if (!options) return false;
  for (int i : forEdge[edge]) {
    if (banned.count(i)) continue;
    const Box &B=boxes[i];
    if (2+count(needed|B.required)>fuel) continue;
    chosen.push_back(i);
    if (search(remain&~B.edges,needed|B.required,fuel-2,banned)) return true;
    chosen.pop_back();
    banned.insert(i);
  }
  return false;
}

int main() {
  std::array<int,8> adj{};
  for (auto [a,b]:edges) {adj[a]|=1<<b;adj[b]|=1<<a;}
  std::set<int> allMasks;
  for (int a=1;a<256;++a) {
    int allowed=255;
    for (int i=0;i<8;++i) if ((a>>i)&1) allowed&=adj[i];
    for (int b=allowed;b;b=(b-1)&allowed) if (a<b) {
      int mask=0;
      for (int e=0;e<18;++e) {
        int u=edges[e][0],v=edges[e][1];
        if ((((a>>u)&1)&&((b>>v)&1))||(((a>>v)&1)&&((b>>u)&1))) mask|=1<<e;
      }
      boxes.push_back({mask,a,b,0});
      for (int u : {a,b}) for (int s=u;s;s=(s-1)&u) if ((s&(s-1))!=0) allMasks.insert(s);
    }
  }
  std::sort(boxes.begin(),boxes.end(),[](Box a,Box b) {
    return smallCount(a.edges)>smallCount(b.edges);
  });
  for (int u:allMasks) {maskIndex[u]=masks.size();masks.push_back(u);}
  expansions.resize(masks.size());
  for (size_t i=0;i<masks.size();++i) {
    int u=masks[i];
    for (int a=(u-1)&u;a;a=(a-1)&u)
      for (int b=(a-1)&u;b;b=(b-1)&u)
        if ((a|b)==u)
          expansions[i].push_back({bit(a)|bit(b),{a,b}});
    auto &q=expansions[i];
    std::sort(q.begin(),q.end(),[](auto &a,auto &b){return count(a.first)<count(b.first);});
  }
  for (size_t i=0;i<boxes.size();++i) {
    auto &B=boxes[i]; B.required=bit(B.left)|bit(B.right);
    for (int e=0;e<18;++e) if ((B.edges>>e)&1) forEdge[e].push_back(i);
  }
  constexpr std::array<int,8> negative{7,12,18,24,33,48,68,130};
  std::array<int,256> positive{}, negativeBits{};
  for (int m=1;m<256;++m) {
    for (int i=0;i<18;++i) {
      auto [a,b]=edges[i];
      if (m&((1<<a)|(1<<b))) positive[m]|=1<<i;
    }
    for (int i=0;i<8;++i) if (m&negative[i]) negativeBits[m]|=1<<i;
  }
  std::vector<int> available=masks;
  for (int i=0;i<8;++i) available.push_back(1<<i);
  struct Term { int x,y,p; Wide req; };
  std::size_t options=0;
  for (int a : available) for (int b : available) {
    if (a>=b) continue;
    int dBad=negativeBits[a]&negativeBits[b],dPos=positive[a]&positive[b];
    if (!dBad || !dPos) continue;
    Wide raw=bit(a)|bit(b);
    std::vector<Term> terms;
    for (int y:available) {
      int standalone=dPos&positive[y];
      if ((dBad&negativeBits[y])||!standalone) continue;
      terms.push_back({0,y,standalone,bit(y)});
    }
    for (const auto &g : boxes) for (int orientation : {0,1}) {
      int x=orientation ? g.right : g.left, y=orientation ? g.left : g.right;
      if (dBad&negativeBits[y]) continue;
      int p=dPos&positive[y];
      if (!(p&~g.edges)||!(g.edges&~p)) continue;
      terms.push_back({x,y,p|g.edges,g.required});
    }
    for (std::size_t i=0;i<terms.size();++i) for (std::size_t j=0;j<i;++j) {
      const auto &u=terms[i],&v=terms[j];
      if (!(u.p&~v.p)||!(v.p&~u.p)) continue;
      bool same=u.x && u.x==v.x;
      int fuel=11-(u.x!=0)-(v.x!=0)+same;
      Wide req=raw|u.req|v.req;
      if (count(req)>fuel) continue;
      ++options;
      if (!search(target&~(u.p|v.p),req,fuel,{})) continue;
      std::array<int,256> wires{};
      for (int k=0;k<8;++k) wires[1<<k]=k;
      int next=8;
      auto emit = [&](const char *op,int l,int r) {
        std::cout<<op<<" "<<l<<" "<<r<<"\n";
        return next++;
      };
      std::cout<<"15 feasible, states "<<states<<", combinations "<<options<<"\n";
      for (auto [joint,pair]:orPlan) wires[joint]=emit("or",wires[pair.first],wires[pair.second]);
      int d=emit("and",wires[a],wires[b]);
      int left=u.x ? emit("or",d,wires[u.x]) : d;
      int right=same ? left : v.x ? emit("or",d,wires[v.x]) : d;
      int prod1=emit("and",left,wires[u.y]),prod2=emit("and",right,wires[v.y]);
      std::vector<int> products{prod2};
      for (int k:chosen) {
        auto B=boxes[k];
        products.push_back(emit("and",wires[B.left],wires[B.right]));
      }
      int out=prod1;
      for(int k:products) out=emit("or",out,k);
      return 0;
    }
  }
  std::cout<<"No 15 witness with one dirty AND used in two terms; combinations "<<options
           <<", states "<<states<<", full covers "<<coverStates<<std::endl;
}
