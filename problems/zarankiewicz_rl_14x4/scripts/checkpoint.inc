// Appended by checkpoint.py just before main. Common code and all original
// search routines are unchanged. No numerical assumptions enter the search.
#include <filesystem>
#include <fstream>
#include <stdexcept>
namespace fs=std::filesystem;
struct Fragment {
    const string digest="REPLACE_DIGEST";
    fstream f;bool saving;u64 sum=14695981039346656037ULL,bytes=0;
    Fragment(const string &path,bool write):saving(write){
        f.exceptions(ios::badbit|ios::failbit);
        f.open(path,ios::binary|(write?(ios::out|ios::trunc):ios::in));
    }
    void part(void *a,size_t n){
       char *p=(char*)a;
       if(saving)f.write(p,n);else f.read(p,n);
       for(size_t i=0;i<n;i++){sum^=static_cast<unsigned char>(p[i]);sum*=1099511628211ULL;}
       bytes+=n;
    }
    void sequence(int n,int g){
       string tag=digest;part(&tag[0],tag.size());
       int stamp[3]={n,g,vlimit};part(stamp,sizeof stamp);
       if(tag!=digest||stamp[0]!=n||stamp[1]!=g||stamp[2]!=vlimit)throw runtime_error("inconsistent level header");
       long long *counts[]={&num_candidates,&num_accept,&num_cut,&num_tails,&num_identified,&num_success,&num_large};
       for(auto a:counts){
          auto prev=*a;part(a,sizeof(*a));if(*a<prev)throw runtime_error("counters went down");
       }
       if(num_success||num_large)throw runtime_error("positive entry in level");
       if(g<=3)for(int mask=0;mask<64;mask++){
          vector<Layout>& bank=F[n][g][mask];
          u64 len=bank.size();part(&len,sizeof len);
          if(!saving){
             if(len>u64(num_accept)||len>100000000ULL)throw runtime_error("implausible length");
             if(!bank.empty())throw runtime_error("duplicate level");
             bank.resize(len);
          }
          for(auto& u:bank){
             part(u.cell,4*n);
             if(!saving){
                u.refresh(n);
                if(u.pmask(n)!=mask||pop(u.blank)!=n-pop(mask)+2-2*g)throw runtime_error("mismatched role data");
                for(int x=0;x<4*n;x++){
                   int y=u.cell[x];
                   if(y==B||y==O)continue;
                   if(y>=4*n||y==x||u.cell[y]!=x)throw runtime_error("invalid pairing in fragment");
                }
             }
          }
       }
       u64 trailer[2]={bytes,sum};
       if(saving)f.write((const char*)trailer,sizeof trailer);
       else{
          f.read((char*)trailer,sizeof trailer);
          if(trailer[0]!=bytes||trailer[1]!=sum||f.peek()!=EOF)throw runtime_error("corrupt or trailing level data");
       }
       f.close();
    }
};
bool restartable(int n,int g){
  static bool writing=false;
  fs::create_directories("levels");
  string key=to_string(n)+"."+to_string(g);
  string path="levels/"+key+".bin";
  if(fs::exists(path)){
     if(writing)throw runtime_error("non-prefix level set");
     Fragment(path,false).sequence(n,g);
     cerr<<"RESTORED "<<key<<" candidates="<<num_candidates<<" stored="<<num_accept<<" t="<<elapsed()<<endl;
  }else{
     writing=true;
     generate(n,g);
     if(num_success||num_large)throw runtime_error("examine positive result before saving");
     Fragment(path+".tmp",true).sequence(n,g);
     fs::rename(path+".tmp",path);
     cerr<<"SAVED "<<key<<" candidates="<<num_candidates<<" stored="<<num_accept<<" t="<<elapsed()<<endl;
  }
  const char* stop=getenv("STOP_AFTER");
  if(stop&&key==stop){cerr<<"INTENTIONAL PAUSE AFTER "<<key<<endl;return true;}
  return false;
}
