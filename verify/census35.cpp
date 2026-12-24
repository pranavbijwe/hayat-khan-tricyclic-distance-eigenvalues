#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <queue>
#include <string>
using namespace std;
struct Core {
 const char* name; int h,E; int eu[6],ev[6]; bool loop;
 int par[6];
};
Core cores[]={
 {"T2",2,4,{0,0,0,0},{1,1,1,1},false,{0,0,0,0}},
 {"T3",3,5,{0,0,0,0,1},{1,1,2,2,2},false,{0,0,1,1,2}},
 {"C4d",4,6,{0,0,0,1,1,1},{2,3,3,2,2,3},false,{0,1,1,2,2,3}},
 {"K4",4,6,{0,0,0,1,1,2},{1,2,3,2,3,3},false,{0,1,2,3,4,5}},
 {"L2",2,4,{0,0,0,0},{0,1,1,1},true,{-1,0,0,0}},
 {"L3a",3,5,{0,0,1,1,1},{0,1,2,2,2},true,{-1,0,1,1,1}},
 {"L3b",3,5,{0,0,0,1,1},{0,1,2,2,2},true,{-1,0,1,2,2}},
 {"L4",4,6,{0,0,1,1,2,2},{0,1,2,3,3,3},true,{-1,0,1,2,3,3}},
};
int Ncore=8;
int Dmax=8;
long long totTuples=0, passCheap=0, passDM=0;
long long testedNoleaf=0, testedLeaf=0, candNoleaf=0, candLeaf=0;
FILE* candf;

const long long P=1000000007LL;
inline long long modpow(long long a,long long e){long long r=1;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}

// test rank of v, Dv, D2v, D3v mod P ==4? D n x n ints (n<=36)
bool rank4_vec(int n, const int (*D)[40], const long long* v){
 static long long cols[4][40];
 for(int i=0;i<n;i++) cols[0][i]=v[i]%P;
 for(int k=1;k<4;k++){
   for(int i=0;i<n;i++){
     long long s=0;
     for(int j=0;j<n;j++) s += (long long)D[i][j]*cols[k-1][j];
     cols[k][i]=s%P;
   }
 }
 // gaussian on 4 columns, n rows; build row matrix n x 4
 long long M[40][4];
 for(int r=0;r<n;r++) for(int c=0;c<4;c++) M[r][c]=cols[c][r];
 int row=0;
 for(int c=0;c<4 && row<n;c++){
   int piv=-1;
   for(int r=row;r<n;r++) if(M[r][c]){piv=r;break;}
   if(piv<0) continue;
   for(int j=0;j<4;j++) swap(M[row][j],M[piv][j]);
   long long inv=modpow(M[row][c],P-2);
   for(int j=0;j<4;j++) M[row][j]=M[row][j]*inv%P;
   for(int r=0;r<n;r++) if(r!=row && M[r][c]){
     long long f=M[r][c];
     for(int j=0;j<4;j++){ M[r][j]=(M[r][j]-f*M[row][j])%P; if(M[r][j]<0)M[r][j]+=P; }
   }
   row++;
   if(row==4) return true;
 }
 return false;
}

bool has_ge4(int n, const int D[40][40]){
 // try a few deterministic vectors; if any gives rank4 -> reject (has >=4 eig)
 static long long v[40];
 // v1: i+1
 for(int i=0;i<n;i++) v[i]=i+1;
 if(rank4_vec(n,D,v)) return true;
 // v2: all ones
 for(int i=0;i<n;i++) v[i]=1;
 if(rank4_vec(n,D,v)) return true;
 // v3: pseudo-random deterministic
 unsigned long long seed=0x9e3779b97f4a7c15ULL ^ (unsigned long long)n*1000003ULL;
 for(int i=0;i<n;i++){ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; v[i]=(seed% (P-1))+1; }
 if(rank4_vec(n,D,v)) return true;
 // v4: squared index
 for(int i=0;i<n;i++) v[i]=(long long)(i+1)*(i+3)+1;
 if(rank4_vec(n,D,v)) return true;
 return false;
}

void record_candidate(const char* fam, Core& c, int L[6], int leafpos){
 if(leafpos<0) candNoleaf++; else candLeaf++;
 fprintf(candf,"%s",fam);
 for(int e=0;e<c.E;e++) fprintf(candf," %d",L[e]);
 fprintf(candf," leaf %d\n",leafpos);
 fflush(candf);
}

int distBFS(int n, const vector<vector<int>>& adj, int s, int d[40]){
 for(int i=0;i<n;i++) d[i]=-1;
 int q[40],head=0,tail=0; d[s]=0; q[tail++]=s;
 while(head<tail){int u=q[head++]; for(int v:adj[u]) if(d[v]<0){d[v]=d[u]+1; q[tail++]=v;}}
 int far=0; for(int x=0;x<n;x++) if(d[x]>far) far=d[x]; return far;
}

void process(Core& c, int L[6]){
 totTuples++;
 int h=c.h,E=c.E;
 for(int i=0;i<E;i++) if(c.par[i]>=0 && L[i]==1){
   for(int j=i+1;j<E;j++) if(c.par[j]==c.par[i] && L[j]==1) return;
 }
 const int INF=1e9;
 int db[4][4]; for(int i=0;i<h;i++)for(int j=0;j<h;j++)db[i][j]=(i==j?0:INF);
 for(int e=0;e<E;e++){int u=c.eu[e],v=c.ev[e],w=L[e]; if(c.loop&&e==0) continue; if(w<db[u][v])db[u][v]=db[v][u]=w;}
 for(int k=0;k<h;k++)for(int i=0;i<h;i++)for(int j=0;j<h;j++) if(db[i][k]+db[k][j]<db[i][j]) db[i][j]=db[i][k]+db[k][j];
 for(int e=0;e<E;e++){int u=c.eu[e],v=c.ev[e]; for(int w=0;w<h;w++) if(L[e]+db[u][w]+db[v][w]>2*Dmax+1) return;}
 passCheap++;
 vector<vector<int>> adj(h);
 for(int e=0;e<E;e++){
   int u=c.eu[e],v=c.ev[e],len=L[e];
   int prev=u;
   for(int t=0;t<len-1;t++){int nv=adj.size(); adj.push_back({}); adj[prev].push_back(nv); adj[nv].push_back(prev); prev=nv;}
   if(!(c.loop&&e==0)){ adj[prev].push_back(v); adj[v].push_back(prev); }
   else { adj[prev].push_back(0); adj[0].push_back(prev); }
 }
 int n=adj.size();
 int D[40][40]; int ecc[40]; int DM=0;
 int tmp[40];
 for(int s=0;s<n;s++){
   int far=distBFS(n,adj,s,tmp); ecc[s]=far; if(far>DM)DM=far;
   for(int j=0;j<n;j++) D[s][j]=tmp[j];
 }
 if(DM>Dmax) return;
 passDM++;
 int S=0; for(int e=0;e<E;e++)S+=L[e];
 if(n!=S-2){ fprintf(stderr,"mismatch\n"); exit(1);}
 if(!c.loop){
   if(n<=35 && DM<=Dmax){
     testedNoleaf++;
     if(!has_ge4(n,D)) record_candidate(c.name,c,L,-1);
   }
   if(S<=36){
     for(int w=0;w<n;w++) if(max(DM,1+ecc[w])<=Dmax){
       // build augmented distance matrix n+1
       int n2=n+1;
       int D2[40][40];
       for(int i=0;i<n;i++)for(int j=0;j<n;j++) D2[i][j]=D[i][j];
       for(int i=0;i<n;i++){ D2[n][i]=D2[i][n]=1+D[w][i]; }
       D2[n][n]=0;
       testedLeaf++;
       if(!has_ge4(n2,D2)) record_candidate(c.name,c,L,w);
     }
   }
 } else if(S<=36){
   int g=L[0];
   for(int pos=1;pos<=g-1;pos++){
     int w=h+pos-1;
     if(max(DM,1+ecc[w])<=Dmax){
       int n2=n+1; int D2[40][40];
       for(int i=0;i<n;i++)for(int j=0;j<n;j++) D2[i][j]=D[i][j];
       for(int i=0;i<n;i++){ D2[n][i]=D2[i][n]=1+D[w][i]; }
       D2[n][n]=0;
       testedLeaf++;
       if(!has_ge4(n2,D2)) record_candidate(c.name,c,L,w);
     }
   }
 }
}

void rec(Core& c,int idx,int S,int Slimit,int L[6]){
 if(idx==c.E){ process(c,L); return; }
 int minL=(c.loop && idx==0)?3:1;
 int rem=c.E-1-idx;
 for(int l=minL; S+l+rem<=Slimit; l++){ L[idx]=l; rec(c,idx+1,S+l,Slimit,L); }
}

int main(int argc,char** argv){
 const char* outpath = (argc > 1) ? argv[1] : "census35_cands.log";
 candf=fopen(outpath,"w");
 if(!candf){ perror("fopen candidate output"); return 1; }
 for(int ci=0;ci<Ncore;ci++){
   Core& c=cores[ci];
   long long t0=totTuples,p0=passCheap,p1=passDM,tn=testedNoleaf,tl=testedLeaf,cn=candNoleaf,cl=candLeaf;
   int L[6];
   rec(c,0,0,37,L);
   printf("%s: tuples %lld cheap %lld DMok %lld tested_nl %lld tested_leaf %lld cand_nl %lld cand_leaf %lld\n",c.name,totTuples-t0,passCheap-p0,passDM-p1,testedNoleaf-tn,testedLeaf-tl,candNoleaf-cn,candLeaf-cl);
   fflush(stdout);
 }
 printf("TOTAL tuples %lld cheap %lld DMok %lld tested_nl %lld tested_leaf %lld cand_nl %lld cand_leaf %lld\n",totTuples,passCheap,passDM,testedNoleaf,testedLeaf,candNoleaf,candLeaf);
 fclose(candf);
 return 0;
}
