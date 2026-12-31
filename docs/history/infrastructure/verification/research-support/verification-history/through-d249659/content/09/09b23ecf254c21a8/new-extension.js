function forwardCell(prefix,growth,last){
 const low=[0];for(const a of prefix)low.push(Math.floor((a+low[low.length-1])/10));
 const far=Array(prefix.length+1);far[prefix.length]=last;
 for(let i=prefix.length-1;i>=0;i--)far[i]=Math.floor((prefix[i]+far[i+1])/10);
 if(far[0]!==growth)return null;
 const out=prefix.map((a,i)=>growth===0?((a+low[i])%10+(a+far[i+1])%10):(i===0?1+a%10:(a+low[i])%10+(prefix[i-1]+far[i])%10));
 return{out,low,far};
}

function pack(p){let n=0;for(const d of p){if(!Number.isInteger(d)||d<0||d>18)throw new Error("bad digit");n=19*n+d;}return n;}
function unpack(n,width){const p=Array(width);for(let i=width-1;i>=0;i--){p[i]=n%19;n=Math.floor(n/19);}if(n!==0)throw new Error("bad packed width");return p;}
function refineSavedEight(g){
 if(g.width!==8||g.base!==19)throw new Error("expected frozen eight-column input");
 if(g.layers.length!==15||g.viable.length!==15||g.growth.length!==14||g.heads.length!==14)throw new Error("bad old shape");
 const oldLive=g.viable.map((ix,s)=>new Set(ix.map(i=>g.layers[s][i])));
 const seeds=g.survivingInitial.flatMap(n=>Array.from({length:19},(_,d)=>[...unpack(n,8),d]));
 const initial=seeds.map(pack);let current=seeds;
 const layers=[initial],edges=[],rejected=[];
 for(let step=0;step<14;step++){
  const next=[],lookup=new Map(),good=[],bad=[];
  for(let from=0;from<current.length;from++)for(let last=0;last<2;last++){
   const cell=forwardCell(current[from],g.growth[step],last);
   if(!cell){bad.push([from,last,0]);continue;}
   if(!g.heads[step].every((v,i)=>cell.out[i]===v)){bad.push([from,last,1]);continue;}
   if(!oldLive[step+1].has(pack(cell.out.slice(0,8)))){bad.push([from,last,2]);continue;}
   const key=pack(cell.out);
   if(!lookup.has(key)){lookup.set(key,next.length);next.push(cell.out);}
   good.push([from,last,lookup.get(key)]);
  }
  if(next.length>19*oldLive[step+1].size)throw new Error("projection cardinality bound failed");
  if(good.length+bad.length!==2*current.length)throw new Error("edge partition failed");
  edges.push(good);rejected.push(bad);layers.push(next.map(pack));current=next;
 }
 let live=new Set(layers[14].map((_,i)=>i));const viable=Array(15);viable[14]=[...live];
 for(let step=13;step>=0;step--){const prev=new Set();for(const[from,last,to]of edges[step])if(live.has(to))prev.add(from);live=prev;viable[step]=[...live].sort((a,b)=>a-b);}
 const survivingInitial=viable[0].map(i=>initial[i]);
 const projection8=[...new Set(survivingInitial.map(n=>Math.floor(n/19)))].sort((a,b)=>a-b);
 const projection7=[...new Set(projection8.map(n=>Math.floor(n/19)))].sort((a,b)=>a-b);
 const projection6=[...new Set(projection7.map(n=>Math.floor(n/19)))].sort((a,b)=>a-b);
 const s8=new Set(projection8),s7=new Set(projection7),s6=new Set(projection6);
 const missing8=g.survivingInitial.filter(n=>!s8.has(n));
 const missing7=g.projection7.filter(n=>!s7.has(n));
 const missing6=g.projection6.filter(n=>!s6.has(n));
 return{schema:"p196.case100.selected-caller-nine-forward.v1",status:"COMPUTATIONAL_OVERAPPROXIMATION_ONLY",a:g.a,u:g.u,width:9,base:19,growth:g.growth,heads:g.heads,layers,edges,rejected,viable,survivingInitial,projection8,projection7,projection6,missing8,missing7,missing6,rejectionCodes:{0:"growth",1:"head",2:"projection not in saved viable eight-column layer"},qualification:"Only new nine-column cells evaluated. Frozen eight-column viable graph reused literally; no old seven/eight-column enumeration. No actual occurrence, Lean execution, kernel acceptance, or global exclusion inferred."};
}
if(typeof module!=="undefined")module.exports={refineSavedEight,pack,unpack};
return {refineSavedEight,pack,unpack};
