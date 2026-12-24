'use strict';
// Computational application: masks encode v=0..18 in original coefficient order.
function values(m){const a=[];for(let v=0;v<19;v++)if(m&(1<<v))a.push(v);return a;}
function rowResidueSupport(masks,target){
  if(!Number.isInteger(target)||target<0||target>=11)throw Error('residue');
  for(const m of masks)if(!Number.isInteger(m)||m<0||(m&~524287))throw Error('coefficient mask');
  const n=masks.length,F=Array(n+1).fill(0),B=Array(n+1).fill(0);
  F[0]=1;B[n]=1<<target;
  for(let i=0;i<n;i++)for(let r=0;r<11;r++)if(F[i]&(1<<r))
    for(const v of values(masks[i]))F[i+1]|=1<<((r+(i%2?10:1)*v)%11);
  for(let i=n-1;i>=0;i--)for(let r=0;r<11;r++)
    for(const v of values(masks[i]))if(B[i+1]&(1<<((r+(i%2?10:1)*v)%11))){B[i]|=1<<r;break;}
  if(!(F[n]&(1<<target)))return{status:'contradiction',supported:masks.map(()=>0),forward:F,backward:B};
  const supported=masks.map((m,i)=>{
    let out=0;for(const v of values(m))for(let r=0;r<11;r++)
      if((F[i]&(1<<r))&&(B[i+1]&(1<<((r+(i%2?10:1)*v)%11)))){out|=1<<v;break;}
    return out;
  });
  return{status:'consistent',supported,forward:F,backward:B};
}
module.exports={rowResidueSupport,values};
