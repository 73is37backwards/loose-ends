// Normalize a full isolation set to the diagonal; no opposite off-diagonal pair may both be one.
// Rank over F_257 equals real rank for 0/1 matrices of order <=6 by Hadamard's determinant bound.
#include <array>
#include <algorithm>
#include <vector>
#include <set>
#include <cstdio>
#include <cstdlib>
using namespace std;
using R=array<int,6>;
int a[6][6],N,target;
long long examined,matching,wrong;
set<R> canonical;
int rank257(){
 int b[6][6]; for(int i=0;i<N;i++)for(int j=0;j<N;j++)b[i][j]=a[i][j];
 int r=0;
 for(int j=0;j<N && r<N;j++){
  int t=r;while(t<N&&!b[t][j])t++;if(t==N)continue;
  if(t!=r)for(int k=j;k<N;k++)swap(b[t][k],b[r][k]);
  int p=b[r][j];
  for(int i=r+1;i<N;i++){int q=b[i][j];if(!q)continue;for(int k=j+1;k<N;k++){int v=(p*b[i][k]-q*b[r][k])%257;b[i][k]=v<0?v+257:v;}b[i][j]=0;}
  r++;
 }
 return r;
}
void rec(int i,int j){
 if(i==N-1){ examined++;if(rank257()!=target)return;matching++;
  R r{};for(int s=0;s<N;s++)for(int t=0;t<N;t++)r[s]|=a[s][t]<<t;
  sort(r.begin(),r.begin()+N); if(!canonical.count(r)){wrong++; if(wrong<5){for(int s=0;s<N;s++){for(int t=0;t<N;t++)printf("%d",a[s][t]);puts("");}}}return;}
 if(j==N){rec(i+1,i+2);return;}
 a[i][j]=a[j][i]=0;rec(i,j+1);a[i][j]=1;rec(i,j+1);a[i][j]=0;a[j][i]=1;rec(i,j+1);a[j][i]=0;
}
int main(){for(N=2;N<=6;N+=2){target=N/2+1;examined=matching=wrong=0; canonical.clear();R p{};for(int i=0;i<N;i++)p[i]=i;do{R r{};for(int i=0;i<N;i++)for(int j=0;j<N;j++)if((p[j]+N-i)%N<N/2)r[i]|=1<<j;sort(r.begin(),r.begin()+N);canonical.insert(r);}while(next_permutation(p.begin(),p.begin()+N));for(int i=0;i<N;i++)for(int j=0;j<N;j++)a[i][j]=(i==j);rec(0,1);printf("N=%d examined=%lld matching=%lld not_equiv=%lld canonical=%zu\n",N,examined,matching,wrong,canonical.size());
 const long long expect_ex[]={3,729,14348907}, expect_matching[]={3,6,120}, expect_wrong[]={2,0,0}; int idx=N/2-1; if(examined!=expect_ex[idx] || matching!=expect_matching[idx] || wrong!=expect_wrong[idx])return EXIT_FAILURE; }}
