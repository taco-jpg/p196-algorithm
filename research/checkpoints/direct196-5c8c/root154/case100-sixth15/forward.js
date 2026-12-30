function forwardCell(prefix,growth,last){
 const low=[0];for(const a of prefix)low.push(Math.floor((a+low[low.length-1])/10));
 const far=Array(prefix.length+1);far[prefix.length]=last;
 for(let i=prefix.length-1;i>=0;i--)far[i]=Math.floor((prefix[i]+far[i+1])/10);
 if(far[0]!==growth)return null;
 const out=prefix.map((a,i)=>growth===0?((a+low[i])%10+(a+far[i+1])%10):(i===0?1+a%10:(a+low[i])%10+(prefix[i-1]+far[i])%10));
 return{out,low,far};
}

function joinedSevenForward(initialGroups) {
 const tailGrowth=[0,1,1,0,0,0,0,1,0,1];
 const tailHeads=[[9,9,10,12,3],[10,9,0,4,6],[1,0,10,4,10],[2,1,0,10],[4,2,1,0],[8,4,2,0],[16,8,4,0],[7,15,12,4],[15,11,5,9],[6,8,7,15]];
 const results=[];
 for(const group of initialGroups){
  const {a,u}=group;if(u>a)continue;
  const growth=[1,0,0,1,...tailGrowth];
  const heads=[[3,6,7,3,11+2*u],[6,12,14,7,2+5*u],[13,5,9,15,5+9*u],[4,9,15,5,11],...tailHeads];
  const initial=group.initial.flatMap(p=>Array.from({length:19},(_,n)=>[...p,n]));
  let current=initial;const layers=[initial],edges=[],rejected=[];
  for(let step=0;step<growth.length;step++){
   const next=[],lookup=new Map(),good=[],bad=[];
   for(let from=0;from<current.length;from++)for(let last=0;last<2;last++){
    const cell=forwardCell(current[from],growth[step],last);
    if(!cell){bad.push([from,last,"growth"]);continue;}
    if(!heads[step].every((v,i)=>cell.out[i]===v)){bad.push([from,last,"head"]);continue;}
    const key=cell.out.join(",");if(!lookup.has(key)){lookup.set(key,next.length);next.push(cell.out);}
    good.push([from,last,lookup.get(key)]);
   }
   edges.push(good);rejected.push(bad);layers.push(next);current=next;
  }
  let live=new Set(layers.at(-1).map((_,i)=>i));const viable=Array(layers.length);viable[viable.length-1]=[...live];
  for(let step=edges.length-1;step>=0;step--){const prev=new Set();for(const [from,last,to]of edges[step])if(live.has(to))prev.add(from);live=prev;viable[step]=[...live].sort((x,y)=>x-y);}
  const survivingInitial=viable[0].map(i=>initial[i]),projection=[...new Map(survivingInitial.map(p=>[p.slice(0,6).join(","),p.slice(0,6)])).values()];
  const missingSixths=group.initial.filter(p=>!projection.some(q=>q.every((v,i)=>v===p[i])));
  results.push({a,u,growth,heads,layers,edges,rejected,viable,survivingInitial,projection,missingSixths});
 }
 return {schema:"p196.case100.selected-caller-seven-forward.v1",status:"COMPUTATIONAL_OVERAPPROXIMATION_ONLY",depth:14,results,qualification:"New seven-column same-path forward join; original six-column initial groups are reused. No inverse layer rerun, actual occurrence, kernel verification, or global claim."};
}
if(typeof module!=="undefined")module.exports={joinedSevenForward};
return joinedSevenForward;
