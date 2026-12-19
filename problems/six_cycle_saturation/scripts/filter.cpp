// Filter graph6 input by C6 saturation; see the problem README for usage.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
using namespace std;
struct Graph {
  unsigned n, m = 0;
  uint64_t adj[63] = {};
  uint64_t target = 0, reached = 0;
  bool bad = false;
  static uint64_t bit(unsigned u){return uint64_t{1} << u;}
  explicit Graph(const string& s):n(unsigned(s.at(0)-63)) {
    assert(n>=1&&n<=62&&s.size()==1+(n*(n-1)/2+5)/6);
    unsigned b=0;
    for(unsigned j=1;j<n;++j) for(unsigned i=0;i<j;++i,++b)
      if((unsigned(s.at(1+b/6)-63)>>(5-b%6))&1) {
        adj[i]|=bit(j); adj[j]|=bit(i); ++m;
      }
  }
  void walk(unsigned v, uint64_t seen, unsigned left) {
    auto free=adj[v]&~seen;
    if(left==1) {
      if(free&target) bad=true;
      reached|=free; return;
    }
    while(free&&!bad) {
      unsigned w=__builtin_ctzll(free); free&=free-1;
      walk(w,seen|bit(w),left-1);
    }
  }
  bool saturated() {
    for(unsigned v=0;v<n;++v) {
      target=adj[v]; reached=0; bad=false;
      walk(v,bit(v),5);
      if(bad || (reached|target|bit(v))!=(bit(n)-1)) return false;
    }
    return true;
  }
};
int main(){
  string s; map<pair<unsigned,unsigned>,uint64_t> counts;
  map<pair<unsigned,unsigned>,pair<uint64_t,string>> accepted;
  while(getline(cin,s)) {
    if(s.empty()||s=="\r"||s==">>graph6<<") continue;
    if(s.back()=='\r')s.pop_back();
    Graph g(s); auto key=make_pair(g.n,g.m); counts[key]++;
    if(g.saturated()){auto &a=accepted[key];a.first++;if(a.second.empty())a.second=s;}
  }
  for(const auto &[key,count]:counts){
    auto [yes,first]=accepted[key];
    cout<<key.first<<" "<<key.second<<" "<<count<<" "<<yes<<" "<<first<<"\n";
  }
}
