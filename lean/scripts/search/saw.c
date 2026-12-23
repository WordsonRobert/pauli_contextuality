#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
int P,L; int (*ln)[5]; int **inc; int *deg;
unsigned long long rs; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%d %d",&P,&L); ln=malloc(sizeof(int[5])*L); deg=calloc(P,sizeof(int));
  for(int i=0;i<L;i++){fscanf(f,"%d %d %d %d %d",&ln[i][0],&ln[i][1],&ln[i][2],&ln[i][3],&ln[i][4]);for(int k=0;k<3;k++)deg[ln[i][k]]++;}
  inc=malloc(sizeof(int*)*P); int*fill=calloc(P,sizeof(int)); for(int p=0;p<P;p++)inc[p]=malloc(sizeof(int)*(deg[p]+1));
  for(int i=0;i<L;i++)for(int k=0;k<3;k++){int p=ln[i][k];inc[p][fill[p]++]=i;}
  double secs=atof(argv[2]); rs=atoll(argv[3])*2654435761ULL+1; const char*init=(argc>4 && argv[4][0]!='-')?argv[4]:NULL; const char*outf=argc>5?argv[5]:"best.txt";
  double T0=argc>6?atof(argv[6]):500.0;
  int*x=malloc(sizeof(int)*P),*bx=malloc(sizeof(int)*P),*v=malloc(sizeof(int)*L); long long*gain=malloc(sizeof(long long)*P);
  if(init){FILE*g=fopen(init,"r");for(int p=0;p<P;p++)fscanf(g,"%d",&x[p]);fclose(g);} else for(int p=0;p<P;p++)x[p]=rnd()&1;
  x[0]=0;
  long long cur=0; for(int i=0;i<L;i++){v[i]=x[ln[i][0]]^x[ln[i][1]]^x[ln[i][2]]^ln[i][3];cur+=v[i]*(long long)ln[i][4];}
  for(int p=0;p<P;p++){long long g=0;for(int k=0;k<deg[p];k++){int i=inc[p][k];g+=v[i]?-ln[i][4]:ln[i][4];}gain[p]=g;}
  long long best=cur; for(int p=0;p<P;p++)bx[p]=x[p];
  clock_t t0=clock(); double T=T0; long it=0;
  while(1){ it++;
    if((it&0xffff)==0){double el=(double)(clock()-t0)/CLOCKS_PER_SEC; if(el>secs)break; T=T0*(1-el/secs)+0.01;}
    int p=1+rnd()%(P-1); long long g=gain[p];
    if(g<=0 || (double)(rnd()%1000000)/1e6 < exp(-g/T)){
      x[p]^=1; cur+=g;
      for(int k=0;k<deg[p];k++){int i=inc[p][k]; v[i]^=1; long long w=ln[i][4];
        for(int t=0;t<3;t++){int q=ln[i][t]; if(q!=p) gain[q]+= v[i]? -2*w:2*w;} }
      gain[p]=-g;
      if(cur<best){best=cur;for(int q=0;q<P;q++)bx[q]=x[q];}
    }
  }
  FILE*o=fopen(outf,"w");for(int p=0;p<P;p++)fprintf(o,"%d\n",bx[p]);fclose(o);
  printf("best %lld\n",best); return 0;}
