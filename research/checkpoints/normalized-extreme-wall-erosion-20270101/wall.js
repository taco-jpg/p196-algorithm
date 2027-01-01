// Node.js; standalone exact local wall check and whole-integer controls.
"use strict";
const C0=[17,13,7,6,9,8,10,15,7,12,4,2,8,18,4,6,9,10,11,16,10,6,13,1,4,11,9,4,5,8,9,8,14,9,10,18,15,13,13,8,1,13,6,7,4,2,8,14,14,7,9,8,2,2];
function wall(C,g,a=18){
  let b=18-a,l=a/18,h=b/18,q=[a,...C,b],lo=[],hi=[],L=[l],H=Array(q.length+1);
  if(C.length&&(C[0]===a||C.at(-1)===b))throw Error("not normalized");
  H[q.length]=h;
  for(let i=0;i<q.length;i++){let v=q[i]+L[i];lo[i]=v%10;L[i+1]=Math.floor(v/10)}
  for(let i=q.length-1;i>=0;i--){let v=q[i]+H[i+1];hi[i]=v%10;H[i]=Math.floor(v/10)}
  if(L.at(-1)!==h||H[0]!==l)throw Error("ports");
  let Y=q.map((_,i)=>lo[i]+(g?(i?hi[i-1]:a/2):hi[i]));
  let j=0,k=Y.length;while(j<k&&Y[j]===a)j++;while(k>j&&Y[k-1]===b)k--;
  if(j>1||Y.length-k>1||g&&(j!==1||k!==Y.length))throw Error("erosion");
  if(!g&&a===18&&(j!==H[1]||Y.length-k!==1-L[q.length-1]))throw Error("F exact boundary");
  return {C:Y.slice(j,k),lossL:1-j,lossR:1-Y.length+k,Y};
}
function realize(q,c){return BigInt(q.map(x=>Math.min(x,9)).join("")+(c===null?"":c)+q.slice().reverse().map(x=>Math.max(0,x-9)).join(""))}
function main(){
  let cnt=0,cases={};
  function walk(C,n){if(!n){if(C.length&&(C[0]===18||C.at(-1)===0))return;
    for(let g of [0,1]){let x=wall(C,g),z=wall(C.map(x=>18-x),g,0);
    if(x.C.map(x=>18-x).join()!=z.C.join()||x.lossL!==z.lossL||x.lossR!==z.lossR)throw Error("comp");
    let k=[g,x.lossL,x.lossR].join();cases[k]=(cases[k]||0)+1;cnt+=2}return}
    for(let i=0;i<19;i++)walk([...C,i],n-1)}
  for(let n=0;n<=4;n++)walk([],n);
  let controls=0,coverage={},s=1234;
  function rnd(n){s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n}
  for(let k=0;k<5000;k++){let a=(k%2)*18,b=18-a,g=Math.floor(k/2)%2,C=Array.from({length:rnd(30)},()=>rnd(19));
    while(C[0]===a)C.shift();while(C.at(-1)===b)C.pop();
    let n=realize([g?18:1,...Array(5).fill(a),...C,...Array(5).fill(b),rnd(19)],k%11===10?null:k%11);
    let st=n.toString(),out=(n+BigInt([...st].reverse().join(""))).toString(),m=out.length>>1;
    let fold=Array.from({length:m},(_,i)=>+out[i]+ +out[out.length-1-i]),W=wall(C,g,a);
    if(out.length-st.length!==g||fold.slice(5,5+W.Y.length).join()!==W.Y.join())throw Error("integer mismatch");
    let key=[a,g,st.length%2].join();coverage[key]=(coverage[key]||0)+1;controls++;
  }
  let data=[];
  for(let K of [5,6,10,20,50,100]){let gs=[0,0,0,1,0,0,0,...Array.from({length:24*K+187},(_,t)=>+(t%4===0))],C=C0,r=0,w=0,ng=0;
    for(let g of gs){let x=wall(C,g);C=x.C;r+=x.lossL;w+=x.lossR;ng+=g}
    data.push({K,T:gs.length,G:ng,leftLoss:r,rightLoss:w,wallLength:C.length,savedL:gs.length-r,savedR:gs.length-w});
  }
  return {cnt,cases,controls,coverage,data};
}
console.log(JSON.stringify(main(),null,2));
