'use strict';
const assert=require('node:assert/strict');
const Q=19,H=18,Z=11,N=H*Z*Q*Q;
const id=(h,z,a,b)=>(((h-1)*Z+z+1)*Q+a)*Q+b;
function decode(i){let b=i%Q;i=(i-b)/Q;let a=i%Q;i=(i-a)/Q;let z=i%Z-1,h=(i-(z+1))/Z+1;return {h,z,a,b}}
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function terminal(z,a,b,l){
 let L=[l,Math.floor((a+l)/10)];L.push(Math.floor((b+L[1])/10));
 let high=[0,0,z<0?L[2]:Math.floor((2*z+L[2])/10)];
 high[1]=Math.floor((b+high[2])/10);high[0]=Math.floor((a+high[1])/10);
 let q=[a,b],d=q.map((v,i)=>v+L[i]-10*L[i+1]),e=q.map((v,i)=>v+high[i+1]-10*high[i]);
 let c=z<0?-1:2*z+L[2]-10*high[2];
 return {d,e,c}
}
let work=0;
function survives(s,live){
 let {h,z,a,b}=s;
 for(let u=0;u<=1;u++){
  let g=h+u>=10,nh=g?1+h%10:2*h+u,headSafe=g?h%10!==1:u!==0;
  for(let l=0;l<=1;l++){
   let {d,e,c}=terminal(z,a,b,l);
   if(!g){
    if(!headSafe&&d[0]===e[0]&&d[1]===e[1])return false;
    work++;if(!live[id(nh,c,d[0]+e[0],d[1]+e[1])])return false;
   }else if(z>=0){
    if(!headSafe&&d[1]===e[0]&&c===e[1])return false;
    work++;if(!live[id(nh,-1,d[1]+e[0],c+e[1])])return false;
   }else for(let p=0;p<=9;p++){
    if(!headSafe&&d[0]===p&&d[1]===e[0])return false;
    work++;if(!live[id(nh,e[1],d[0]+p,d[1]+e[0])])return false;
   }
  }
 }
 return true;
}
let live=new Uint8Array(N).fill(1),count=N,rounds=[N],status='complete',cap=20000000;
while(true){
 let next=live.slice(),nn=count;
 for(let i=0;i<N;i++)if(live[i]){
  if(!survives(decode(i),live)){next[i]=0;nn--}
  if(work>cap){status='UNKNOWN work cap';break}
 }
 if(status!=='complete')break;
 rounds.push(nn);live=next;
 if(nn===count){count=nn;break}count=nn;
}
let witness=null;
if(status==='complete'&&count){
 let i=live.findIndex(x=>x),s=decode(i),q=[s.h,5,s.a,s.b],hi=q.map(v=>Math.min(9,v)),lo=q.map((v,j)=>v-hi[j]).reverse(),digits=hi.concat(s.z<0?[]:[s.z],lo),n=BigInt(digits.join('')),m=n+rev(n);
 assert(m!==rev(m));assert(survives(s,live));
 witness={s,n:String(n),next:String(m),seed:String(n===rev(n)?m:n),winningStates:Array.from(live).flatMap((v,i)=>v?[decode(i)]:[])};
}
console.log(JSON.stringify({status,states:N,rounds,count,work,witness,scope:'one minimal 2-terminal-pair robust controller, independent adversarial head/terminal carries and G pending; genuine finite seed if nonempty, not all actual trajectories if empty'}));
