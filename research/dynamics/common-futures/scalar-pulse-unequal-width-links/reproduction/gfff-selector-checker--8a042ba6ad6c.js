
const assert=(x,m)=>{if(!x)throw Error(m)};
const rep=(x,n)=>Array.from({length:n},()=>x);
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const f=n=>n+rev(n);
const safe=n=>n>0n&&rev(n)!==n;
function lit(q,c){let hi=q.map(x=>Math.min(9,x)),lo=q.map((x,i)=>x-hi[i]).reverse();return BigInt([...hi,...(c===null?[]:[c/2]),...lo].join(''))}
function raw(n){let d=n.toString().split('').map(Number),m=Math.floor(d.length/2);return{q:d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),c:d.length%2?2*d[m]:null,W:d.length}}
function actual(n){let a=raw(n),d=n.toString().split('').reverse().map(Number),C=[0];for(let i=0;i<d.length;i++)C.push(Math.floor((d[i]+d[d.length-1-i]+C[i])/10));return{...a,C,g:C[d.length],s:a.q.map((q,i)=>q-10*C[i+1]+C[d.length-i])}}
const code=(l,h)=>2*l+h, L=x=>x>>1,H=x=>x&1;
const pack=(cs,p0,p3)=>cs.reduce((k,x,i)=>k+(x<<(2*i)),0)+1024*(p0+1)+1024*12*(p3+1);
function unpack(k){return{c:Array.from({length:5},(_,i)=>(k>>(2*i))&3),p0:((k>>10)%12)-1,p3:Math.floor(k/(1024*12))-1}}
function solve(E,maxStates=147456){
 const target=actual(E),final=raw(f(E)),m=target.q.length,W=target.W;
 assert(target.g===1&&target.q[0]===10,'E head/g');
 const g=[1,0,0,1,1], width=[W-2,W-1,W-1,W-1,W,W+1], M=width.map(x=>Math.floor(x/2)),P=width.map(x=>x%2);
 let init=[1,0,0,1,1].map(x=>code(0,x)),N=new Map([[pack(init,0,0),{prev:null,q:null}]]),counts=[], layers=[N];
 for(let i=0;i<=m;i++){
  let next=new Map(),steps=0;
  for(const [key,rec] of N){
   const st=unpack(key),nc=st.c.slice();
   let p0=st.p0,p3=st.p3;
   // desired tprev for final G from target shadow; identical if s equal
   const tprev4=i===0?0:target.s[i-1]-(target.s[i-1]===10?11:target.s[i-1]===-1?-11:0);
   function walk(t,val,root){
    if(t===5){
     if(i<M[5]) {if(val!==final.q[i])return;}
     else if(i===M[5] && P[5]) {if(val!==final.c)return;}
     else if(i===M[5]&&!P[5]) {if(val!==null)return;}
     let k=pack(nc,p0,p3);if(!next.has(k))next.set(k,{prev:key,q:root});
     return;
    }
    if(i>M[t]) {walk(t+1,null,root);return;}
    let c=st.c[t],l=L(c),h=H(c),pt=t===0?st.p0:t===3?st.p3:t===4?tprev4:0;
    if(i===M[t]){
     if(P[t]===0){
      if(l!==h)return;
      if(g[t]===1)walk(t+1,2*pt,root);
      else walk(t+1,null,root);
     }else{
      if(val===null||val%2||val<0||val>18||Math.floor((val+l)/10)!==h)return;
      if(g[t]===0)walk(t+1,2*(val+l-10*h),root);
      else walk(t+1,val-9*h+pt,root);
     }
     return;
    }
    let q=val;if(!Number.isInteger(q)||q<0||q>18)return;
    let ll=Math.floor((q+l)/10),s=q-10*ll+h;
    if(t===4&&s!==target.s[i])return;
    for(let hh=0;hh<2;hh++){
     if(Math.floor((q+hh)/10)!==h)continue;
     nc[t]=code(ll,hh);
     let out,old0=p0,old3=p3;
     if(g[t]===0)out=2*q+l+hh-10*(ll+h);
     else{
      out=i===0?1+q-10*ll:s+pt;
      const td=q+ll-10*h;
      if(t===0)p0=td;
      if(t===3)p3=td;
     }
     walk(t+1,out,root);p0=old0;p3=old3;
    }
    nc[t]=c;
   }
   if(i<M[0]){
    const qs=i===0?[11]:rep(0,19).map((_,x)=>x);
    for(let q of qs)walk(0,q,q);
   }else if(i===M[0]&&P[0]){
    for(let c=0;c<=18;c+=2)walk(0,c,c);
   }else walk(0,null,null);
  }
  counts.push([i,N.size,next.size]);N=next;layers.push(N);
  if(N.size===0)return{status:'empty',counts,width:width[0]};
  if(N.size>maxStates)return{status:'unknown-cap',counts,width:width[0]};
 }
 let k=N.keys().next().value,sol=[];
 for(let i=m;i>=0;i--){let r=layers[i+1].get(k);sol[i]=r.q;k=r.prev;}
 let q=sol.slice(0,M[0]),c=P[0]?sol[M[0]]:null,n=lit(q,c),ns=[n];
 for(let t=0;t<5;t++){assert(actual(n).g===g[t],'candidate clock '+t);assert(safe(n),'unsafe candidate '+t);n=f(n);ns.push(n);}
 assert(JSON.stringify(raw(n))===JSON.stringify(final),'candidate final mismatch');
 assert(JSON.stringify(actual(ns[4]).s)===JSON.stringify(target.s),'candidate shadow mismatch');
 assert(safe(n)&&safe(f(n)),'candidate common future unsafe');
 return{status:'found',q,c,counts,width:width[0],rows:ns.map(raw),shared:f(n).toString()};
}
function A(u,v,odd){return lit([11,...rep(6,u),4,4,...rep(6,v)],odd?6:null)}
function run(u,v,odd){let n=A(u,v,odd),trace=[actual(n)];for(let t=0;t<8;t++){assert(safe(n),'unsafe old');n=f(n);trace.push(actual(n));}assert(trace.slice(0,8).map(x=>x.g).join('')==='10011000','old calendar');assert(safe(n)&&safe(f(n))&&safe(f(f(n))),'old endpoint unsafe');return{old:trace.map(x=>({q:x.q,c:x.c,g:x.g})),E:n.toString(),sol:solve(n)}}

let receipt=[];
for(let odd of [false,true]){
 const r=run(7,4,odd);assert(r.sol.status==='empty','expected complete prefix dead');
 assert(JSON.stringify(r.sol.counts.map(x=>x[2]))===JSON.stringify([4,16,32,20,2,0]),'state counts');
 let n=A(7,4,odd);for(let t=0;t<=8;t++){
  const z=actual(n),j=z.q.length-2,b=t%2,cut=i=>[z.C[i],z.C[z.W-i]];
  for(let i of [6,7,j,j+1])assert(JSON.stringify(cut(i))===JSON.stringify([b,b]),'pump full ports');
  n=f(n);
 }
 receipt.push({odd,width:r.sol.width,counts:r.sol.counts,Ehead:actual(BigInt(r.E)).s.slice(0,6)});
}
console.log(JSON.stringify({result:'PASS exact empty prefix',receipt}));
