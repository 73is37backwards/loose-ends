// Test wrapper for the unchanged closure kernel; build with C++20.
#pragma GCC diagnostic push
// Only the renamed, uncalled main loses C++'s implicit return 0.
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main referee_main
#include "referee.cpp"
#undef main
#pragma GCC diagnostic pop
int main(){
 init();
 int n,v;
 while(cin>>n){
   Layout u{};int p[57];for(int&i:p)i=-1;
   for(int i=0;i<4*n;i++){
     cin>>v;
     u.cell[i]=v==0?O:B;
     if(v>0){
       if(p[v]>=0)u.tie(p[v],i);
       else p[v]=i;
     }
   }
   Rules r;cout<<r.run(u,n)<<" "<<r.outstanding<<"\n";
 }
}
