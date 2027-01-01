// Exact finite-subset inverse cover for all independent P53 timer stock widths.
// Zero in calendar is F, one is G, oldest first. Physical center and head are checked.
// A repeated subset is a proof of periodicity in the stock length, not a finite-width cutoff.
const data={"P0":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2],"W0":[16,14,15,8,10,15,11,12,18,0,13,5,0,5,17,8,2,5,7,18,5,17,0,5,5,13,2,0,17,10,14,7,10,5,5,7,8,2,5,7,17,14,16,13,9,15,2,4,16,1,8,7,10,6,0,18,2,18,10,5,12,1,9,18],"Wr":[0,17,15,16,11,12,10,10,15,1,14,0,0,8,9,5,15,0,12,10,4,9,4,15,14,10,7,17,9,10,13,7,4,4,17,16,15,0,13,5,7,8,5,15,10,2,16,5,7,12,9,17,2,4,18,11,12,12,0,2,15,8,13,4,4],"Wc":[15,1,18,7,10,16,9,10,12,4,12,4,3,2,15,17,10,2,14,0,10,12,0,13,7,2,8,7,5,15,5,9,0,2,17,17,11,15,7,7,12,13,8,0,15,4,12,5,5,0,7,17,17,2,5,15,5,10,14,4,4],"tail":[14,16,17],"mins":[8,1,0,1]};
function inverseCoverage(data, maxDepth=3){
 const D=[0,1], Q=Array.from({length:19},(_,i)=>i);
 const encode=(g,l,h,p)=>g?(l*2+h)*10+p:l*2+h;
 const decode=(g,s)=>g?[Math.floor(s/20),Math.floor(s/10)%2,s%10]:[Math.floor(s/2),s%2,0];
 const tables=[0,1].map(g=>{
   const n=g?40:4, inv=Array.from({length:n},()=>Array.from({length:19},()=>[])), fwd=Array.from({length:n},()=>Array.from({length:19},()=>[]));
   for(let s=0;s<n;s++){
     const [l,h,p]=decode(g,s);
     for(const q of Q)for(const j of D){
       if(Math.floor((q+j)/10)!==h)continue;
       const L=(q+l)%10,H=(q+j)%10, c=Math.floor((q+l)/10),y=L+(g?p:H),t=encode(g,c,j,H);
       inv[s][y].push([t,q]);fwd[s][q].push([t,y]);
     }
   }
   return {inv,fwd};
 });
 function solve(gs,blocks,center){
   const T=gs.length, growth=gs.reduce((a,b)=>a+b,0), pT=Number(center!==null), p0=(pT+growth)%2, k=Math.floor((p0+growth)/2);
   const base=gs.map(g=>g?40:4), mul=base.map((_,i)=>base.slice(0,i).reduce((a,b)=>a*b,1));
   const states=s=>base.map((b,i)=>Math.floor(s/mul[i])%b);
   const pack=ss=>ss.reduce((a,b,i)=>a+b*mul[i],0);
   const init=pack(gs.map(g=>encode(g,0,g,g?1:0)));
   let work=0,maxSubset=0;
   const memo=new Map();
   function edges(s,y,head=false){
     const key=s*38+2*y+Number(head);
     if(memo.has(key))return memo.get(key);
     const ss=states(s),out=new Set();
     function rec(i,q,z){
       if(i<0){out.add(z);return;}
       for(const [t,x] of tables[gs[i]].inv[ss[i]][q]){
         if(head&&x===0)continue;
         rec(i-1,x,z+t*mul[i]);
       }
     }
     rec(T-1,y,0);const a=[...out];memo.set(key,a);return a;
   }
   function step(ss,y,head=false){
     const out=new Set();for(const s of ss)for(const t of edges(s,y,head))out.add(t);
     work++;maxSubset=Math.max(maxSubset,out.size);return [...out].sort((a,b)=>a-b);
   }
   function iterate(ss,ys){for(const y of ys)ss=step(ss,y);return ss;}
   function powers(ss,y,min){
     for(let j=0;j<min;j++)ss=step(ss,y);
     const seen=new Map(),list=[];let j=0;
     for(;;j++){
       const key=ss.join(",");
       if(seen.has(key)){
         const first=seen.get(key),period=j-first;
         return list.map((set,i)=>({set,min:min+i,period:i<first?0:period}));
       }
       if(j>=4000)throw Error("subset period limit; no conclusion");
       seen.set(key,j);list.push(ss);ss=step(ss,y);
     }
   }
   function finish(s,suffix){
     const ss=states(s);
     function layer(i,qs,c){
       if(i===T)return c===center&&qs.length===suffix.length&&qs.every((q,j)=>q===suffix[j]);
       const g=gs[i];
       function extend(j,state,ys){
         if(j<qs.length){
           for(const [t,y] of tables[g].fwd[state][qs[j]])if(extend(j+1,t,[...ys,y]))return true;
           return false;
         }
         const [l,h,p]=decode(g,state);
         if(c===null)return l===h&&layer(i+1,ys,g?p:null);
         if(Math.floor((2*c+l)/10)!==h)return false;
         const digit=(2*c+l)%10;
         return g?layer(i+1,[...ys,digit+p],null):layer(i+1,ys,digit);
       }
       return extend(0,ss[i],[]);
     }
     if(p0===0)return layer(0,[],null);
     for(let c=0;c<=9;c++)if(layer(0,[],c))return true;
     return false;
   }
   let bs=blocks.map(b=>Array.isArray(b)?b.slice():{...b});
   let suffix=[];
   // The target's last variable stock is 0^Z, Z>=7.
   if(Array.isArray(bs.at(-1))){if(k>bs.at(-1).length)throw Error("terminal split exceeds fixed tail");suffix=bs.at(-1).splice(bs.at(-1).length-k,k)}else{if(k>bs.at(-1).min)throw Error("terminal split requires new domain");bs.at(-1).min-=k;suffix=Array(k).fill(bs.at(-1).q);}
   const first=bs[0].shift();
   let branches=[{set:step([init],first,true),cell:[]}];
   for(const b of bs){
     if(Array.isArray(b)){branches=branches.map(({set,cell})=>({set:iterate(set,b),cell}));}
     else{
       let next=[];
       for(const {set,cell} of branches)for(const a of powers(set,b.q,b.min)){
         next.push({set:a.set,cell:[...cell,{name:b.name,min:a.min+(b===bs.at(-1)?k:0),period:a.period}]});
       }
       branches=next;
     }
     if(branches.length>100000)throw Error("too many branches; no conclusion");
   }
   const rows=branches.map(b=>({cell:b.cell,finalStates:b.set.length,accept:b.set.filter(s=>finish(s,suffix)).length}));
   return {calendar:gs.join(""),startOdd:p0,removedPairs:k,rows,work,maxSubset,cache:memo.size};
 }
 const blocks=[data.P0,{name:"U",q:9,min:data.mins[0]},data.W0,{name:"H",q:9,min:data.mins[1]},data.Wr,{name:"V",q:9,min:data.mins[2]},data.Wc,{name:"Z",q:9,min:data.mins[3]},data.tail];
 const results=[];let viable=[[]];
 for(let t=1;t<=maxDepth;t++){
  let next=[];
  for(const tail of viable)for(const g of [0,1]){
    const gs=[g,...tail];
    const product=gs.reduce((n,v)=>n*(v?40:4),1);
    if(product*38>Number.MAX_SAFE_INTEGER)throw Error("state packing exceeds exact Number");
    const z=solve(gs,blocks,null);results.push(z);
    if(z.rows.some(r=>r.accept>0))next.push(gs);
  }
  viable=next;if(!viable.length)break;
 }
 return results;
}




console.log(JSON.stringify(inverseCoverage(data,Number(process.argv[2]||5)),null,2));
