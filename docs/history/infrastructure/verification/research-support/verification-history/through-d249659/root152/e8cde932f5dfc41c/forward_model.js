function forwardCell(prefix,growth,last){
 const low=[0];for(const a of prefix)low.push(Math.floor((a+low[low.length-1])/10));
 const far=Array(prefix.length+1);far[prefix.length]=last;
 for(let i=prefix.length-1;i>=0;i--)far[i]=Math.floor((prefix[i]+far[i+1])/10);
 if(far[0]!==growth)return null;
 const out=prefix.map((a,i)=>growth===0?((a+low[i])%10+(a+far[i+1])%10):(i===0?1+a%10:(a+low[i])%10+(prefix[i-1]+far[i])%10));
 return{out,low,far};
}
function selectedCallerForward(){
 const growth=[0,1,1,0,0,0,0,1,0,1];
 const heads=[[9,9,10,12,3],[10,9,0,4,6],[1,0,10,4,10],[2,1,0,10],[4,2,1,0],[8,4,2,0],[16,8,4,0],[7,15,12,4],[15,11,5,9],[6,8,7,15]];
 let current=Array.from({length:10},(_,i)=>({prefix:[4,9,15,5,11,9+i],origins:[9+i]}));
 const layers=[current],edges=[],rejected=[];
 for(let step=0;step<growth.length;step++){
  const next=new Map(),accepted=[],bad=[];
  for(const node of current)for(let last=0;last<2;last++){
   const cell=forwardCell(node.prefix,growth[step],last);
   const reason=!cell?"growth_mismatch":step===0&&(cell.far[5]!==1||cell.low[5]!==1)?"original100_seam":!heads[step].every((a,i)=>cell.out[i]===a)?"retained_head_mismatch":null;
   if(reason){bad.push({prefix:node.prefix,last,reason,cell});continue}
   const key=cell.out.join(",");if(!next.has(key))next.set(key,{prefix:cell.out,origins:[]});
   const dest=next.get(key);dest.origins=[...new Set(dest.origins.concat(node.origins))].sort((a,b)=>a-b);
   accepted.push({source:node.prefix,last,growth:growth[step],out:cell.out,low:cell.low,far:cell.far,origins:node.origins});
  }
  current=[...next.values()].sort((a,b)=>a.prefix.join(",").localeCompare(b.prefix.join(",")));
  layers.push(current);edges.push(accepted);rejected.push(bad);
 }
 const finalOrigins=[...new Set(current.flatMap(x=>x.origins))].sort((a,b)=>a-b);
 return{schema:"p196-original100-selected-caller-six-column-forward-v1",status:"FINITE_LOCAL_OVERAPPROXIMATION_ONLY",growth,heads,layers,edges,rejected,counts:layers.map(x=>x.length),final_origins:finalOrigins,excluded_initial_sixths:Array.from({length:10},(_,i)=>9+i).filter(x=>!finalOrigins.includes(x)),qualification:"New composition of the retained seven-step100 history and selected687 future caller. No old inverse layer replay; terminal carries at depth6 remain independent existential ports; no actual orbit occurrence or all-time exclusion."};
}
