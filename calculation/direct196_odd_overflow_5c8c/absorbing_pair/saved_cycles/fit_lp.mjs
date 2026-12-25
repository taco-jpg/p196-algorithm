export const fitLinearProgram = function(A,b,c,milliseconds=15000){
 const m=b.length,n=c.length,E=1e-9,start=Date.now(),D=Array.from({length:m+2},()=>new Float64Array(n+2)),B=[],N=[];
 for(let i=0;i<m;i++){for(let j=0;j<n;j++)D[i][j]=A[i][j];B[i]=n+i;D[i][n]=-1;D[i][n+1]=b[i];}
 for(let j=0;j<n;j++){N[j]=j;D[m][j]=-c[j];}N[n]=-1;D[m+1][n]=1;let pivots=0;
 function pivot(r,s){
  if(Date.now()-start>milliseconds)throw Error("bounded LP action exhausted");
  const inv=1/D[r][s];pivots++;
  for(let i=0;i<m+2;i++)if(i!==r){const ratio=D[i][s]*inv;if(ratio!==0)for(let j=0;j<n+2;j++)if(j!==s)D[i][j]-=D[r][j]*ratio;}
  for(let j=0;j<n+2;j++)if(j!==s)D[r][j]*=inv;
  for(let i=0;i<m+2;i++)if(i!==r)D[i][s]*=-inv;
  D[r][s]=inv;[B[r],N[s]]=[N[s],B[r]];
 }
 function simplex(phase){
  const x=phase===1?m+1:m;
  for(;;){
   let s=-1;for(let j=0;j<=n;j++){if(phase===2&&N[j]===-1)continue;if(s<0||D[x][j]<D[x][s]-E||Math.abs(D[x][j]-D[x][s])<=E&&N[j]<N[s])s=j;}
   if(s<0||D[x][s]>=-E)return true;
   let r=-1;for(let i=0;i<m;i++)if(D[i][s]>E){if(r<0)r=i;else{const aa=D[i][n+1]/D[i][s],bb=D[r][n+1]/D[r][s];if(aa<bb-E||Math.abs(aa-bb)<=E&&B[i]<B[r])r=i;}}
   if(r<0)return false;pivot(r,s);
  }
 }
 let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-E){pivot(r,n);if(!simplex(1)||D[m+1][n+1]<-E||Math.abs(D[m+1][n+1])>E)return{status:"infeasible",pivots};for(let i=0;i<m;i++)if(B[i]===-1){let s=-1;for(let j=0;j<=n;j++)if(Math.abs(D[i][j])>E&&(s<0||N[j]<N[s]))s=j;if(s>=0)pivot(i,s);}}
 if(!simplex(2))return{status:"unbounded",pivots};
 const x=new Array(n).fill(0),dual=new Array(m).fill(0);for(let i=0;i<m;i++)if(B[i]<n&&B[i]>=0)x[B[i]]=D[i][n+1];
 for(let j=0;j<=n;j++)if(N[j]>=n)dual[N[j]-n]=D[m][j];
 return{status:"optimal_float",objective:D[m][n+1],x,dual,pivots,milliseconds:Date.now()-start};
};
