#include "n76.h"
#include <random>
int main(int argc,char**argv){
    int w=atoi(argv[1]); long N=atol(argv[2]);
    load_phases("phases.txt");
    mt19937_64 rng(12345);
    double sumlog=0;
    V Q(w),Z;
    for(int t=0;t<76;t++){
        long ok=0;
        for(long i=0;i<N;i++){
            for(int j=0;j<w;j++) Q[j]=rng()%19;
            if(succ(t,Q,Z)) ok++;
        }
        double p=(double)ok/N;
        sumlog+=log10(max(p,1e-12));
        printf("t=%d p=%.4f\n",t,p);
    }
    printf("sum log10 p_t over 76 phases = %.2f  (random-map expected cycle count ~ 10^%.1f)\n",sumlog,sumlog);
}
