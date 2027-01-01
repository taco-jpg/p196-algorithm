// Exact synchronized two-clock image-aware game. Source only until independently tested.
function imageGame(){
 const cls=q=>q===0?1:q===9?2:q===11?4:q<9?8:16;
 const N=[4,40],enc=(g,l,h,p)=>g?(l*2+h)*10+p:l*2+h;
 const dec=(g,s)=>g?[s>=20?1:0,Math.floor(s/10)%2,s%10]:[Math.floor(s/2),s%2,0];
 const table=N.map((n,g)=>Array.from({length:n},(_,s)=>{
   const [l,h,p]=dec(g,s);return Array.from({length:19},(_,q)=>{
     const z=[];for(let j=0;j<2;j++){
       if(Math.floor((q+j)/10)!==h)continue;
       const L=(q+l)%10,H=(q+j)%10,R=g?p:H;
       z.push({t:enc(g,Math.floor((q+l)/10),j,H),y:L+R,safe:L!==R});
     }return z;
   });
 }));
 const initial=g=>enc(g,0,g,g?1:0);
 function term(g,s,c){
   const [l,h,p]=dec(g,s);
   if(c===10)return l===h?{c:g?p:10,born:null,safe:false}:null;
   if(Math.floor((2*c+l)/10)!==h)return null;
   const d=(2*c+l)%10;
   return g?{c:10,born:p+d,safe:p!==d}:{c:d,born:null,safe:false};
 }
 const good=v=>{let a=v.mask|cls(v.head)|cls(v.tail);if(v.c!==10)a|=cls(2*v.c);return Boolean((a&20)&&(v.head!==11||(a&26)));};
 const cache=new Map(),arcCache=new Map();let visits=0,arcsBuilt=0;
 function arcs(g0,g1,s0,s1){
   const key=((g0*2+g1)*40+s0)*40+s1;if(arcCache.has(key))return arcCache.get(key);
   const out=[],seen=new Set(),n=N[g1];
   for(let a=0;a<=18;a++)for(const e of table[g0][s0][a])for(const f of table[g1][s1][e.y]){
     const t=e.t*n+f.t,b=cls(e.y),c=cls(f.y),w=Number(e.safe),k=((t*2+w)*32+b)*32+c;
     if(!seen.has(k)){seen.add(k);out.push([t,b,c,w]);}
   }arcCache.set(key,out);arcsBuilt++;return out;
 }
 function middle(g0,g1,s0,s1,priorSafe){
   const key=(((g0*2+g1)*40+s0)*40+s1)*2+Number(priorSafe);if(cache.has(key))return cache.get(key);
   const n=N[g1],nprod=N[g0]*n,seen=new Uint8Array(nprod*2048),queue=[(2*(s0*n+s1)+Number(priorSafe))*1024],sets=Array.from({length:32},()=>[]);
   seen[queue[0]]=1;
   for(let i=0;i<queue.length;i++){
     const z=queue[i],pair=z>>11,safe=(z>>10)&1,im=(z>>5)&31,om=z&31;
     if(im)sets[im].push(z);
     for(const [t,b,c,w] of arcs(g0,g1,Math.floor(pair/n),pair%n)){
       const x=((2*t+(safe|w))*32+(im|b))*32+(om|c);
       if(!seen[x]){seen[x]=1;queue.push(x);}
     }
   }visits+=queue.length;cache.set(key,sets);return sets;
 }
 function edges(v,visit){
   let count=0;
   for(let g0=0;g0<2;g0++)for(let g1=0;g1<2;g1++){
     const headSeen=new Set();
     for(let a=1;a<=18;a++)for(const e of table[g0][initial(g0)][a]){
       if(e.y!==v.head)continue;
       for(const f of table[g1][initial(g1)][e.y]){
         const hk=[e.t,f.t,Number(e.safe),f.y].join(",");if(headSeen.has(hk))continue;headSeen.add(hk);
         for(const z of middle(g0,g1,e.t,f.t,e.safe)[v.mask]){
           const pair=z>>11,safe=Boolean((z>>10)&1),om=z&31,n=N[g1],s0=Math.floor(pair/n),s1=pair%n;
           function final(s,taily){
             const t=term(g1,s,v.c);if(!t)return false;
             const w={head:f.y,tail:t.born===null?taily:t.born,c:t.c,mask:t.born===null?om:om|cls(taily)};
             count++;return visit(w)===true;
           }
           if(!(v.c===10&&g0===1)){
             const pcs=(v.c===10||g0===1)?[10]:[0,1,2,3,4,5,6,7,8,9];
             for(let aLast=0;aLast<=18;aLast++)for(const aEdge of table[g0][s0][aLast]){
               if(aEdge.y!==v.tail)continue;
               for(const pc of pcs){
                 const t0=term(g0,aEdge.t,pc);
                 if(!t0||t0.born!==null||t0.c!==v.c||!(safe||aEdge.safe||t0.safe))continue;
                 for(const bEdge of table[g1][s1][v.tail])if(final(bEdge.t,bEdge.y))return count;
               }
             }
           }
           if(g0===1&&v.c===10)for(let pc=0;pc<10;pc++){
             const t0=term(g0,s0,pc);if(!t0||t0.c!==10||t0.born!==v.tail||!(safe||t0.safe))continue;
             for(const bEdge of table[g1][s1][v.tail])if(final(bEdge.t,bEdge.y))return count;
           }
         }
       }
     }
   }return count;
 }
 function abstract(n){
   const s=String(n),q=[];for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);
   if(q.length<3)throw Error("short");
   return {head:q[0],tail:q.at(-1),mask:q.slice(1,-1).reduce((a,b)=>a|cls(b),0),c:s.length%2?+s[Math.floor(s.length/2)]:10};
 }

 // Group all tails and centers at once; cache exact terminal relations.
 const finishCache=new Map();
 function finishes(g0,g1,s0,s1,safe){
   const key=(((g0*2+g1)*40+s0)*40+s1)*2+Number(safe);
   if(finishCache.has(key))return finishCache.get(key);
   const out=[],seen=new Set();
   function join(tail,c){
     for(const bEdge of table[g1][s1][tail]){
       const t=term(g1,bEdge.t,c);if(!t)continue;
       const source=tail*11+c,target=(t.born===null?bEdge.y:t.born)*11+t.c,extra=t.born===null?0:cls(bEdge.y);
       const k=(source*209+target)*32+extra;
       if(!seen.has(k)){seen.add(k);out.push([source,target,extra]);}
     }
   }
   for(let a=0;a<=18;a++)for(const e of table[g0][s0][a]){
     if(!(safe||e.safe))continue;
     for(let pc=0;pc<=10;pc++){
       const t=term(g0,e.t,pc);if(t&&t.born===null)join(e.y,t.c);
     }
   }
   if(g0)for(let pc=0;pc<10;pc++){
     const t=term(g0,s0,pc);if(t&&t.born!==null&&(safe||t.safe))join(t.born,t.c);
   }
   finishCache.set(key,out);return out;
 }
 function group(head,mask,visit){
   for(let g0=0;g0<2;g0++)for(let g1=0;g1<2;g1++){
     const headSeen=new Set();
     for(let a=1;a<=18;a++)for(const e of table[g0][initial(g0)][a]){
       if(e.y!==head)continue;
       for(const f of table[g1][initial(g1)][head]){
         const hk=[e.t,f.t,Number(e.safe),f.y].join(",");
         if(headSeen.has(hk))continue;headSeen.add(hk);
         for(const z of middle(g0,g1,e.t,f.t,e.safe)[mask]){
           const pair=z>>11,safe=Boolean((z>>10)&1),om=z&31,n=N[g1];
           for(const [source,target,extra] of finishes(g0,g1,Math.floor(pair/n),pair%n,safe)){
             if(visit(source,(f.y-1)*209+target,om|extra)===true)return;
           }
         }
       }
     }
   }
 }

 const countStats=()=>({middleStarts:cache.size,middleVisits:visits,arcStates:arcsBuilt});
 return {edges,good,abstract,countStats,group};
}
function controls(E,count=250){
 let rng=20261231>>>0,checks=0;
 const rnd=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n;};
 const step=n=>n+BigInt(String(n).split("").reverse().join(""));
 const key=v=>[v.head,v.tail,v.c,v.mask].join(",");
 for(let i=0;i<count;i++){
   const len=6+rnd(21),s=String(1+rnd(9))+Array.from({length:len-1},()=>rnd(10)).join(""),a=BigInt(s),b=step(a),c=step(b);
   if(String(b)===String(b).split("").reverse().join(""))continue;
   const u=E.abstract(b),v=E.abstract(c);let hit=false;
   E.edges(u,w=>{if(key(w)===key(v)){hit=true;return true;}return false;});
   if(!hit)throw Error("missing genuine two-clock path "+s);checks++;
 }
 return {checks,...E.countStats()};
}

function bulk(E,maxPass=12){
 const N=18*209*31,pack=(head,slot,mask)=>((head-1)*209+slot)*31+mask-1;
 const unpack=id=>{const mask=id%31+1;id=Math.floor(id/31);const slot=id%209;return {head:Math.floor(id/209)+1,tail:Math.floor(slot/11),c:slot%11,mask};};
 const lose=new Uint8Array(N);let n=0,unrealized=0;
 for(let i=0;i<N;i++)if(!E.good(unpack(i))){lose[i]=1;n++;}
 const ranks=[n];let callbacks=0;
 // Use a fresh per-group array; all marks only depend on already established losses.
 for(let pass=0;pass<maxPass&&n<N;pass++){
   let add=0;
   for(let head=1;head<=18;head++)for(let mask=1;mask<=31;mask++){
     const alive=new Uint8Array(209),seen=new Uint8Array(209);let left=0;
     for(let j=0;j<209;j++)if(!lose[pack(head,j,mask)]){alive[j]=1;left++;}
     if(!left)continue;
     E.group(head,mask,(source,target,outMask)=>{
       callbacks++;
       if(alive[source]){
         seen[source]=1;
         if(lose[target*31+outMask-1]){
           lose[pack(head,source,mask)]=1;alive[source]=0;left--;add++;
         }
       }
       return left===0;
     });
     for(let j=0;j<209;j++)if(alive[j]&&!seen[j]){lose[pack(head,j,mask)]=1;add++;unrealized++;}
   }
   n+=add;ranks.push(add);if(add===0)break;
 }
 const closed=n===N||ranks.at(-1)===0;
 const winner=n<N&&closed?unpack(lose.findIndex(v=>!v)):null;
 return {states:N,losing:n,surviving:N-n,closed,ranks,unrealized,callbacks,winner,...E.countStats()};
}
function compareGroup(E,count=90){
 const key=w=>((w.head-1)*209+w.tail*11+w.c)*31+w.mask-1;
 let checked=0;
 for(let h=1;h<=18;h+=2)for(const mask of [1,2,4,8,16,7,18,31]){
   let source=((h*17+mask*19)%209),a=new Set(),b=new Set();
   E.group(h,mask,(s,target,om)=>{if(s===source)a.add(target*31+om-1);return false;});
   E.edges({head:h,tail:Math.floor(source/11),c:source%11,mask},w=>{b.add(key(w));return false;});
   if(a.size!==b.size||[...a].some(v=>!b.has(v)))throw Error("group mismatch "+[h,mask,source]);
   checked++;
   if(checked>=count)return {checked,...E.countStats()};
 }
 return {checked,...E.countStats()};
}
if(typeof require!=="undefined"&&require.main===module){const E=imageGame();console.log(JSON.stringify({controls:controls(E,250),comparison:compareGroup(E),result:bulk(E)},null,2));}
if(typeof module!=="undefined")module.exports={imageGame,controls,bulk,compareGroup};
