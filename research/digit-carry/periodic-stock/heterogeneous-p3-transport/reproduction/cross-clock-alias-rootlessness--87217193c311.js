// Exact cross-clock F alias into the first G image of heterogeneous orientation source.
// Also exact head gate for ALL such F aliases, no terminal assumptions in the inverse obstruction.
const assert=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rep=(x,k)=>Array.from({length:k},()=>x).flat(),rev=x=>BigInt([...String(x)].reverse().join(''));
function literal(q,c){let a=q.map(v=>Math.min(9,v)),b=q.map((v,i)=>v-a[i]);return BigInt(a.join('')+(c===null?'':String(c/2))+b.reverse().join(''))}
function fold(n){let a=[...String(n)].map(Number),m=a.length>>1;return {q:a.slice(0,m).map((v,i)=>v+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
function original(u,v,w){return [9,...rep([14,4,9],u),14,16,9,...rep([2,16,9],v-1),2,4,9,...rep([14,4,9],w-1)]}
function alias(u,v,w){return [5,2,4,17,...rep([1,9,17],u-1),1,16,2,...rep([16,9,2],v-1),16,2,17,...rep([1,9,17],w-2),1,14,16,13]}
function target(u,v,w){return [10,...rep([4,9,14],u),4,12,6,...rep([12,9,6],v-1),12,6,14,...rep([4,9,14],w-1),8]}
function step(q,c){let m=q.length,l=[0],h=Array(m+1);for(let i=0;i<m;i++)l.push(+(q[i]+l[i]>=10));h[m]=c===null?l[m]:+(c+l[m]>=10);for(let i=m-1;i>=0;i--)h[i]=+(q[i]+h[i+1]>=10);let a=q.map((x,i)=>(x+l[i])%10),b=q.map((x,i)=>(x+h[i+1])%10),g=h[0],center=c===null?null:(c+l[m])%10,y=a.map((v,i)=>v+(g?(i===0?1:b[i-1]):b[i]));if(g&&c!==null){y.push(center+b[m-1]);center=null}else if(g)center=b[m-1];return {q:y,c:center===null?null:2*center,g,l,h,b}}
for(let [u,v,w] of [[4,4,4],[5,4,4],[4,5,4],[4,4,5]]){
 let q=original(u,v,w),r=alias(u,v,w),p=target(u,v,w),Q=literal(q,18),R=literal(r,null),g=step(q,18),f=step(r,null);
 assert(g.g===1&&f.g===0&&g.c===null&&f.c===null&&eq(g.q,p)&&eq(f.q,p),'exact cross-clock folded alias');
 let Q1=Q+rev(Q),R1=R+rev(R);assert(eq(fold(Q1),{q:p,c:null})&&eq(fold(R1),{q:p,c:null}),'real arithmetic');
 assert(Q!==rev(Q)&&R!==rev(R)&&Q1!==rev(Q1)&&R1!==rev(R1)&&Q1+rev(Q1)===R1+rev(R1),'safe T2 coalescence');
}
function inv(p,y){let l=p&1,h=p>>1,R=[];for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+l>=10),a=(q+l)%10,b=(q+hp)%10;if(h===+(q+hp>=10)&&a+b===y)R.push({q,p:lp+2*hp})}return R}
function word(p,ys){let R=[{p,q:[]}];for(let y of ys)R=R.flatMap(x=>inv(x.p,y).map(z=>({p:z.p,q:x.q.concat(z.q)})));return R}
const A=[4,9,14],B=[12,9,6],C=[4,12,6],D=[12,6,14];
function gate(p,w,q,np){assert(word(p,w).some(x=>x.p===np&&eq(x.q,q)),'fixed physical port path')}
gate(0,[10],[5],0);gate(0,A,[2,4,17],1);gate(1,A,[1,9,17],1);gate(1,C,[1,16,2],2);gate(2,B,[16,9,2],2);gate(2,D,[16,2,17],1);gate(1,A,[1,14,16],3);gate(3,[8],[13],3);
assert(eq(word(0,[10,...A]),[{p:1,q:[5,2,4,17]}]),'universal F-alias head');
const bit=(x,i)=>(x>>i)&1;
function old(h){
 let R=[{l:0,H:1,d:1}],counts=[];
 for(let y of [5,2,4,17]){
  let S=new Map();
  for(let st of R){
   function dfs(t,y,l,H){
    let lo=bit(st.l,t),hi=bit(st.H,t);
    if(t===0){let a=y-st.d;if(a<0||a>9)return;
     for(let q=0;q<=18;q++)if((q+lo)%10===a)for(let hp=0;hp<=1;hp++)if(hi===+(q+hp>=10)){
      let lp=+(q+lo>=10),b=(q+hp)%10,n={l:l|lp,H:H|hp,d:b};S.set([n.l,n.H,n.d].join(','),n)}
    }else for(let z of inv(lo+2*hi,y))dfs(t-1,z.q,l|((z.p&1)<<t),H|((z.p>>1)<<t));
   }dfs(h,y,0,0)
  }
  R=[...S.values()];counts.push(R.length)
 }
 assert(!R.length,'head prefix death');return {h,counts}
}
console.log(JSON.stringify({scope:'all u,v,w>=4; exact independent F inverse loops, all such F aliases rootless after3',old:[old(1),old(2)]}));
