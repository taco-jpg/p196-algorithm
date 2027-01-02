"use strict";
function experiment(trials=24000,horizon=100) {
 let seed=196; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const full=(h,c)=>h.concat(c===null?[]:[c],h.slice().reverse());
 const split=q=>[q.slice(0,q.length>>1),q.length%2?q[q.length>>1]:null];
 const norm=q=>{let c=[0],d=[];for(let x of q){let z=x+c.at(-1);c.push(z>=10?1:0);d.push(z%10)}if(c.at(-1))d.push(1);return [d,c]};
 const step=q=>{let [d,c]=norm(q);return [d.map((x,i)=>x+d[d.length-1-i]),c]};
 const safe=q=>q[0]>0&&q.some(x=>x>=10)&&q.some(x=>x!==0&&x!==11);
 const splice=(h,i,j,a,n)=>h.slice(0,i).concat(Array(n).fill(a),h.slice(j));
 const inflate=(q,i,a,k)=>{let [h,c]=split(q);return full(splice(h,i,i+2,a,k+2),c)};
 const equal=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const key=(q,i)=>i+":"+q.join(",");
 let st={trials:0,steps:0,virtual:0,contact:0,negative:0,positive:0,integerChecks:0,expandedChecks:0,repeats:0,rejected:0,maxDepth:0},witness=null;
 function advance(q,i){
   let a=q[i],k=i+1,n=q.length;
   if(q[i+1]!==a||!safe(q))return null;
   let [Q,cs]=step(q),g=cs.at(-1),l=cs[k],r=cs[n+g-k];
   if(Math.floor((a+l)/10)!==l||Math.floor((a+r)/10)!==r||(g&&q[n-k]!==a))return null;
   let y=2*a-9*(l+r),[h,c]=split(Q);
   if(k>h.length)return null;
   let u=k,v=k;while(u>0&&h[u-1]===y)u--;while(v<h.length&&h[v]===y)v++;
   // Canonical marker may be adjacent to true center, but never at the leading digit.
   if(u===0)return null;
   let m=v-u,delta=m-2,guard=Math.max(0,-delta);
   let R=full(splice(h,u,v,y,2),c);
   if(!safe(R))return null;
   return {R,u,delta,guard,m,Q,y};
 }
 function verify(q,i,e,k){
   let x=inflate(q,i,q[i],k),z=inflate(e.R,e.u,e.y,k+e.delta);
   if(!equal(step(x)[0],z))throw Error("physical");
   st.expandedChecks++;
   let digits=norm(x)[0].slice().reverse().join(""),N=BigInt(digits),rev=BigInt(digits.split("").reverse().join(""));
   let M=BigInt(norm(z)[0].slice().reverse().join(""));
   if(N===rev||N+rev!==M)throw Error("integer");
   st.integerChecks++;
 }
 for(let t=0;t<trials&&!witness;t++){
   let h=[],n=3+rand(18);
   for(let j=0;j<n;j++)h.push(rand(19));
   h[0]=1+rand(18);
   let i=1+rand(n-1),a=rand(19);
   // Canonicalize arbitrary cut, including virtual stocks of initial length zero.
   let u=i,v=i;while(u>0&&h[u-1]===a)u--;while(v<h.length&&h[v]===a)v++;
   if(u===0)continue;
   h=splice(h,u,v,a,2);i=u;
   let q=full(h,rand(2)?null:2*rand(10)),seen=new Map(),history=[],balance=0,minimum=0;
   st.trials++;
   for(let s=0;s<horizon;s++){
     if(q.length>300||!safe(q))break;
     let id=key(q,i);
     if(seen.has(id)){
       let p=seen.get(id),cycle=history.slice(p.s),gain=balance-p.balance;
       st.repeats++;
       if(gain>0){
         let credit=0,b=0;for(let row of cycle){credit=Math.max(credit,row.e.guard-b);b+=row.e.delta}
         let x=credit;for(let row of cycle){verify(row.q,row.i,row.e,x);x+=row.e.delta}
         witness={cycle:cycle.map(row=>({q:row.q,i:row.i,delta:row.e.delta,guard:row.e.guard})),credit,gain,seed: norm(inflate(q,i,q[i],credit))[0].slice().reverse().join("")};
       }
       break;
     }
     seen.set(id,{s,balance});let e=advance(q,i);if(!e){st.rejected++;break}
     st.steps++; if(e.m===0)st.virtual++;if(e.m>2)st.contact++;if(e.delta<0)st.negative++;if(e.delta>0)st.positive++;
     if(st.steps%29===0||t<10)verify(q,i,e,e.guard+rand(13));
     history.push({q,i,e});balance+=e.delta;minimum=Math.min(minimum,balance);q=e.R;i=e.u;st.maxDepth=Math.max(st.maxDepth,s+1);
   }
 }
 return {st,witness,seed};
}
console.log(JSON.stringify(experiment(),null,2));
