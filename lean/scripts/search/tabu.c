#include <stdio.h>
#include <stdlib.h>
#include <time.h>
int P,L; int (*ln)[4]; int **inc; int *deg;
unsigned long long rs; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int *x,*v,*gain; long *tabu; int cur;
void flip(int p){ x[p]^=1; cur+=gain[p];
  for(int k=0;k<deg[p];k++){int i=inc[p][k]; v[i]^=1; for(int t=0;t<3;t++){int q=ln[i][t]; if(q!=p) gain[q]+= (v[i]? -2:2);} }
  gain[p]=-gain[p]; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%d %d",&P,&L); ln=malloc(sizeof(int[4])*L); deg=calloc(P,sizeof(int));
  for(int i=0;i<L;i++){fscanf(f,"%d %d %d %d",&ln[i][0],&ln[i][1],&ln[i][2],&ln[i][3]);for(int k=0;k<3;k++)deg[ln[i][k]]++;}
  inc=malloc(sizeof(int*)*P); int*fill=calloc(P,sizeof(int)); for(int p=0;p<P;p++)inc[p]=malloc(sizeof(int)*deg[p]);
  for(int i=0;i<L;i++)for(int k=0;k<3;k++){int p=ln[i][k];inc[p][fill[p]++]=i;}
  double secs=atof(argv[2]); rs=atoll(argv[3])*2654435761ULL+12345; const char*init=argv[4]; const char*outf=argv[5];
  int ten0=atoi(argv[6]), tenr=atoi(argv[7]); long stall=atol(argv[8]);
  x=malloc(sizeof(int)*P); int*bx=malloc(sizeof(int)*P); v=malloc(sizeof(int)*L); gain=malloc(sizeof(int)*P); tabu=calloc(P,sizeof(long));
  if(init[0]!='-'){FILE*g=fopen(init,"r");for(int p=0;p<P;p++)fscanf(g,"%d",&x[p]);fclose(g);} else for(int p=0;p<P;p++)x[p]=rnd()&1;
  cur=0; for(int i=0;i<L;i++){v[i]=x[ln[i][0]]^x[ln[i][1]]^x[ln[i][2]]^ln[i][3];cur+=v[i];}
  for(int p=0;p<P;p++){int g=0;for(int k=0;k<deg[p];k++)g+=v[inc[p][k]]?-1:1;gain[p]=g;}
  int best=cur; for(int p=0;p<P;p++)bx[p]=x[p];
  clock_t t0=clock(); long it=0, last=0; int *cand=malloc(sizeof(int)*P);
  while(1){ it++;
    if((it&1023)==0){double el=(double)(clock()-t0)/CLOCKS_PER_SEC; if(el>secs)break;}
    int bg=1<<30,nc=0;
    for(int p=0;p<P;p++){int g=gain[p]; int ok=(tabu[p]<=it)||(cur+g<best); if(!ok)continue;
      if(g<bg){bg=g;nc=0;} if(g==bg)cand[nc++]=p;}
    if(nc==0)continue;
    int p=cand[rnd()%nc]; flip(p); tabu[p]=it+ten0+(tenr?rnd()%tenr:0);
    if(cur<best){best=cur;last=it;for(int q=0;q<P;q++)bx[q]=x[q]; fprintf(stderr,"%ld %d\n",it,best);}
    if(it-last>stall){ // perturb from best
      for(int q=0;q<P;q++) if(x[q]!=bx[q]) flip(q);
      for(int r=0;r<P/20;r++) flip(rnd()%P);
      last=it; }
  }
  FILE*o=fopen(outf,"w");for(int p=0;p<P;p++)fprintf(o,"%d\n",bx[p]);fclose(o);
  printf("best %d it %ld\n",best,it); return 0;}
