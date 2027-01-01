// Exact finite-subset inverse cover for all independent P53 timer stock widths.
// Zero in calendar is F, one is G, oldest first. Physical center and head are checked.
// A repeated subset is a proof of periodicity in the stock length, not a finite-width cutoff.
const data={"P0":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],"W0":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"Wr":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6],"Wc":[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]};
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
   if(k>bs.at(-1).min)throw Error("terminal split requires new domain");
   bs.at(-1).min-=k;suffix=Array(k).fill(bs.at(-1).q);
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

 function witnessed(gs,params,requirements,budget=400000){
   const T=gs.length, growth=gs.reduce((a,b)=>a+b,0), pT=0, p0=(pT+growth)%2,k=Math.floor((p0+growth)/2);
   const base=gs.map(g=>g?40:4), mul=base.map((_,i)=>base.slice(0,i).reduce((a,b)=>a*b,1));
   const states=s=>base.map((b,i)=>Math.floor(s/mul[i])%b), pack=ss=>ss.reduce((a,b,i)=>a+b*mul[i],0);
   const init=pack(gs.map(g=>encode(g,0,g,g?1:0)));
   let qs=[],cuts=[];
   for(const [name,p,y] of [["U",data.P0,9],["H",data.W0,18],["V",data.Wr,9],["Z",data.Wc,0]]){
     qs.push(...p);cuts.push({name,y,i:qs.length+Math.floor(params[name]/2)});qs.push(...Array(params[name]).fill(y));
   }
   const suffix=qs.splice(qs.length-k,k);
   let memo=new Map(),max=0;
   function edges(s,y,head=false){
     let key=s*38+2*y+Number(head);
     if(memo.has(key))return memo.get(key);
     const ss=states(s),out=new Set();
     function rec(i,q,z){
       if(i<0){out.add(z);return;}
       for(const [t,x] of tables[gs[i]].inv[ss[i]][q])if(!head||x>0)rec(i-1,x,z+t*mul[i]);
     }
     rec(T-1,y,0);const a=[...out];memo.set(key,a);return a;
   }
   function localWitness(s,y,t,head=false){
     const ss=states(s),tt=states(t);
     function rec(i,q){
       if(i<0)return [q];
       for(const [u,x] of tables[gs[i]].inv[ss[i]][q])if(u===tt[i]&&(!head||x>0)){
         const z=rec(i-1,x);if(z)return [...z,q];
       }
       return null;
     }
     return rec(T-1,y);
   }
   function terminal(s){
     const ss=states(s);
     function layer(i,qs,c,history){
       if(i===T)return c===null&&qs.length===suffix.length&&qs.every((q,j)=>q===suffix[j])?history:null;
       const g=gs[i];
       function extend(j,state,ys){
         if(j<qs.length){
           for(const [t,y] of tables[g].fwd[state][qs[j]]){const z=extend(j+1,t,[...ys,y]);if(z)return z;}
           return null;
         }
         const [l,h,p]=decode(g,state);
         if(c===null)return l===h?layer(i+1,ys,g?p:null,[...history,{qs:ys,center:g?p:null}]):null;
         if(Math.floor((2*c+l)/10)!==h)return null;
         const digit=(2*c+l)%10,out=g?[...ys,digit+p]:ys,cc=g?null:digit;
         return layer(i+1,out,cc,[...history,{qs:out,center:cc}]);
       }
       return extend(0,ss[i],[]);
     }
     if(!p0)return layer(0,[],null,[{qs:[],center:null}]);
     for(let c=0;c<=9;c++){const z=layer(0,[],c,[{qs:[],center:c}]);if(z)return z;}
     return null;
   }

   const path=[init],col=[],bad=new Set(),cutAt=new Map(cuts.map(c=>[c.i,c]));
   let visited=0,term=null,limit=false,deepest=0;
   // DFS only seeks a witness; a budget stop never counts as an exclusion.
   function dfs(i,s){
     deepest=Math.max(deepest,i);
     if(++visited>budget){limit=true;return false;}
     const key=i*base.reduce((a,b)=>a*b,1)+s;
     if(bad.has(key))return false;
     if(i===qs.length){term=terminal(s);if(term)return true;bad.add(key);return false;}
     const cut=cutAt.get(i);
     if(cut){
       const w=localWitness(s,cut.y,s);
       if(!w||(!(cut.name in requirements)?false:requirements[cut.name].some(([j,q])=>w[j]!==q))){bad.add(key);return false;}
     }
     for(const t of edges(s,qs[i],i===0)){
       const w=localWitness(s,qs[i],t,i===0);if(!w)continue;
       path.push(t);col.push(w);
       if(dfs(i+1,t))return true;
       path.pop();col.pop();
       if(limit)return false;
     }
     bad.add(key);return false;
   }

   // Lock the actual periodic exterior to the independent original thick macro,
   // not the rootless arbitrary 8-step head chosen by the first witness.
   function physical(row){
     const raw=row.q.concat(row.center===null?[]:[2*row.center],row.q.slice().reverse()),C=[0],D=[];
     for(const q of raw){const n=q+C.at(-1);D.push(n%10);C.push(Math.floor(n/10));}
     const g=C.at(-1);if(g)D.push(g);
     const m=D.length>>1, next={q:D.slice(0,m).map((q,i)=>q+D[D.length-1-i]),center:D.length%2?D[m]:null};
     const ports=Array.from({length:row.q.length+1},(_,i)=>encode(g,C[i],C[raw.length-i],g?D[raw.length-i]:0));
     return {g,next,ports};
   }
   const reference=[{q:data.P0.concat(Array(15).fill(9),data.W0,Array(19).fill(18),data.Wr,Array(15).fill(9),data.Wc,Array(10).fill(0)),center:null}];
   for(let i=0;i<24;i++)reference.push(physical(reference.at(-1)).next);
   const refs=reference.slice(24-T),refPorts=refs.slice(0,-1).map(physical),locked=cuts[0].i;
   if(refPorts.some((r,i)=>r.g!==gs[i]))throw Error("reference calendar mismatch");
   if(refs.at(-1).q.slice(0,locked).some((q,i)=>q!==qs[i]))throw Error("reference output head mismatch");
   for(let i=0;i<locked;i++){
     const s=pack(refPorts.map(r=>r.ports[i])),t=pack(refPorts.map(r=>r.ports[i+1]));
     if(s!==path.at(-1)||!edges(s,qs[i],i===0).includes(t))throw Error("reference head transition mismatch");
     path.push(t);col.push(refs.map(r=>r.q[i]));
   }

   if(!dfs(locked,path.at(-1)))return {requirements,visited,deepest,limit,reason:limit?"budget, no conclusion":"complete search no witness",cache:memo.size};
   const filterCounts=[];max=visited;
   const rows=Array.from({length:T+1},(_,j)=>({q:col.map(c=>c[j]).concat(term[j].qs),center:term[j].center}));
   const loops=cuts.map(c=>({...c,values:localWitness(path[c.i],c.y,path[c.i]),ports:states(path[c.i])}));
   const fold=n=>{const d=String(n).split("").map(Number),m=d.length>>1;return {q:d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),center:d.length%2?d[m]:null};};
   const realize=({q,center})=>BigInt(q.map(x=>Math.min(x,9)).join("")+(center===null?"":center)+q.map(x=>x-Math.min(x,9)).reverse().join(""));
   // Independent arithmetic validation, including one extension at each stock and joint extension.
   let controls=0;
   for(const extra of [[0,0,0,0],[1,0,0,0],[0,2,0,0],[0,0,3,0],[0,0,0,4],[2,3,4,5]]){
     const rr=rows.map((row,j)=>{
       const q=row.q.slice();
       for(let z=loops.length-1;z>=0;z--)q.splice(loops[z].i,0,...Array(extra[z]).fill(loops[z].values[j]));
       return {q,center:row.center};
     });
     let n=realize(rr[0]);
     for(let j=0;j<=T;j++){
       const f=fold(n);
       if(JSON.stringify(f)!==JSON.stringify(rr[j]))throw Error("direct integer mismatch");
       if(!rr[j].q.some(x=>x%2))throw Error("no parameter-independent odd witness");
       if(String(n)===String(n).split("").reverse().join(""))throw Error("unsafe");
       if(j<T){const m=n+BigInt(String(n).split("").reverse().join(""));if(String(m).length-String(n).length!==gs[j])throw Error("clock mismatch");n=m;}
       controls++;
     }
   }
   return {requirements,filterCounts,max,loops,rows,controls,calendar:gs.join(""),params};
 }
 return witnessed;

}




const w=inverseCoverage(data);console.log(JSON.stringify(w([0,0,0,1,0,0,0,1,0,0,0],{"U":15,"H":13,"V":15,"Z":7},{"U":[[3,9]],"H":[[3,9]],"V":[[3,9]],"Z":[[3,9]]},600000),null,2));
