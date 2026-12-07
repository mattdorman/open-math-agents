#pragma once

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <set>
#include <vector>

// Rows are the small and other products of E107NineBracketCut.rows, followed
// by their forbidden parity. Each triple uses local slots 0 through 8.
namespace NineBracketSearch {
using Minor = std::array<int,9>;
constexpr int factors[9][13] = {
{0,1,3,0,2,6,0,1,2,0,3,6,1},
{0,1,6,2,6,7,0,6,7,1,2,6,0},
{0,3,8,1,3,7,0,3,7,1,3,8,1},
{0,2,3,3,4,8,0,3,4,2,3,8,1},
{1,5,6,2,3,5,1,2,5,3,5,6,0},
{1,3,5,1,6,7,1,3,6,1,5,7,1},
{2,3,4,2,5,6,2,3,6,2,4,5,0},
{2,4,8,3,7,8,2,3,8,4,7,8,1},
{2,4,6,2,7,8,2,4,7,2,6,8,1},
};

struct Random {
  std::uint64_t state;
  std::uint32_t next() {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return std::uint32_t(state >> 24);
  }
};

// positive(i,j,k) is the raw oriented sign, in the supplied LABEL numbering.
// Drawing labels may be arbitrary; pass the 32 distinct stationary labels.
// Results are raw minor embeddings in those labels.
template <class Positive>
std::vector<Minor> find(Positive positive, const std::array<int,32>& labels,
                        unsigned limit, double seconds, std::uint64_t seed=107) {
  using Clock=std::chrono::steady_clock;
  const auto start=Clock::now();
  Random random{seed ? seed : 1};
  auto holds=[&](const Minor& v, int r) {
    const int *t=factors[r];
    return (bool(positive(labels[v[t[0]]],labels[v[t[1]]],labels[v[t[2]]])) ^
            bool(positive(labels[v[t[3]]],labels[v[t[4]]],labels[v[t[5]]])) ^
            bool(positive(labels[v[t[6]]],labels[v[t[7]]],labels[v[t[8]]])) ^
            bool(positive(labels[v[t[9]]],labels[v[t[10]]],labels[v[t[11]]]))) == t[12];
  };
  auto score=[&](const Minor& v) {
    int n=0;
    for(int r=0;r<9;r++) n+=holds(v,r);
    return n;
  };
  std::set<Minor> result;
  for(std::uint64_t sample=0;result.size()<limit;sample++) {
    if((sample&4095)==0 && std::chrono::duration<double>(Clock::now()-start).count()>=seconds) break;
    Minor v;
    std::uint32_t used=0;
    for(int i=0;i<9;i++) {
      int x;
      do { x=int(random.next()>>27); } while ((used>>x)&1u);
      used |= 1u<<x;
      v[i]=x;
    }
    int errors=0;
    for(int r=0;r<9;r++) if(!holds(v,r) && ++errors>2) break;
    if(errors>2) continue;
    // Replace a label in a failing row, preferring a strict improvement and
    // randomly breaking ties. The occasional downhill step escapes a plateau.
    for(int step=0;step<=8;step++) {
      std::array<int,9> missing{};
      int nm=0;
      used=0;
      for(int i=0;i<9;i++) {
        used |= 1u<<v[i];
        if(!holds(v,i)) missing[nm++]=i;
      }
      if(nm==0) {
        Minor placed;for(int i=0;i<9;i++) placed[i]=labels[v[i]];
        result.insert(placed);
        break;
      }
      if(step==8) break;
      int fail=missing[random.next()%nm], slots=0;
      for(int k=0;k<12;k++) slots |= 1<<factors[fail][k];
      int high=0, ties=0;
      Minor next=v;
      for(int h=0;h<9 && high<9;h++) if(slots&(1<<h)) {
        int original=v[h];
        for(int x=0;x<32;x++) {
          if((used>>x)&1u) continue;
          v[h]=x;
          if(!holds(v,fail)) continue;
          int val=score(v);
          if(val>high) {high=val;ties=1;next=v;}
          else if(val==high && random.next()%++ties==0) next=v;
          if(high==9) break;
        }
        v[h]=original;
      }
      if(high==0 || (high<9-nm && (random.next()&7)>0)) break;
      v=next;
    }
  }
  return {result.begin(),result.end()};
}
}
