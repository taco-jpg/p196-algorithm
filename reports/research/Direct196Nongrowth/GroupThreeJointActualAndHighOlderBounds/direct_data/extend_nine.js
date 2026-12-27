"use strict";
function extendNine(input,data){
 const groups=new Map(input.groups.map(([F7,Q7])=>[F7+":"+Q7,{F7,Q7,seeds:0,terminal:0,guard9:0,byF8:new Map(),examples:new Map()}]));
 const clocks=[1,1,1,0,0,0,1,0,0],names=["F","A","E","D","U","R","Q","S","T"],div=x=>Math.floor(x/10);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 let nodes=0;
 data.all_surviving_carry_windows.forEach((seed,seedIndex)=>{
  const key=seed.exit+":"+seed.column7[6],G=groups.get(key);if(!G)return;
  if(!seed.all_known_guards||seed.column8.length!==9||seed.low9.length!==9||seed.back9.length!==9)throw Error("saved seed");
  G.seeds++;
  if(!G.byF8.has(seed.F8))G.byF8.set(seed.F8,{F8:seed.F8,seeds:0,terminal:0,guard9:0,F9:new Set(),Q9:new Set(),S9:new Set(),patterns:new Map()});
  const F=G.byF8.get(seed.F8);F.seeds++;
  const col=[],low=[],back=[];
  function visit(stage,value){
   nodes++;if(!Number.isInteger(value)||value<0||value>18)return;
   const l=seed.low9[stage],b=seed.back9[stage],ln=div(value+l);
   for(let bn=0;bn<=1;bn++){
    if(div(value+bn)!==b)continue;
    col[stage]=value;low[stage]=ln;back[stage]=bn;
    if(stage===8){
     G.terminal++;F.terminal++;
     if(!guard(col[7],seed.low9[7]+back[7],seed.low9[8]+back[8]))continue;
     G.guard9++;F.guard9++;F.F9.add(col[0]);F.Q9.add(col[6]);F.S9.add(col[7]);
     const rec={seed_index:seedIndex,F7:seed.exit,Q7:seed.column7[6],F8:seed.F8,F9:col[0],column9:col.slice(),low10:low.slice(),back10:back.slice(),
       prior_column8:seed.column8,prior_low9:seed.low9,prior_back9:seed.back9};
     const pk=JSON.stringify([col[0],col[6],col[7],seed.low9[7],back[7],seed.low9[8],back[8]]);
     if(!F.patterns.has(pk))F.patterns.set(pk,rec);
     const ek=seed.F8+":"+col[0];if(!G.examples.has(ek))G.examples.set(ek,rec);
    }else{
     const next=clocks[stage]===1
      ? value+seed.column8[stage]+l+b-10*(ln+seed.back8[stage])
      : 2*value+l+bn-10*(ln+b);
     visit(stage+1,next);
    }
   }
  }
  for(let f9=0;f9<=18;f9++)visit(0,f9);
 });
 const sort=xs=>[...xs].sort((a,b)=>a-b);
 return{schema:"p196-ten-eleven-column-nine-window-extension-v1",status:"DATA_ONLY_NECESSARY_LOCAL_WINDOWS",input_source:input.data,names,clocks,nodes,
  groups:[...groups.values()].map(G=>({F7:G.F7,Q7:G.Q7,seeds:G.seeds,terminal:G.terminal,guard9:G.guard9,
   byF8:[...G.byF8.values()].sort((a,b)=>a.F8-b.F8).map(F=>({F8:F.F8,seeds:F.seeds,terminal:F.terminal,guard9:F.guard9,
     F9:sort(F.F9),Q9:sort(F.Q9),S9:sort(F.S9),guard_patterns:[...F.patterns.values()]})),
   representatives_by_F8_F9:[...G.examples.values()]})),
  qualifications:["This extends the already-saved column8 windows by one actual local column; the old producer is not run.",
   "Every new reflected carry obeys the quotient recurrence and all coefficients lie0..18. The SAME ninth guard is imposed.",
   "The new reflected10 bits remain exposed. No full-width completion, symmetry realization, actual196 ancestry or later guard is asserted.",
   "Results are DATA; any exclusion requires a separate ordinary Lean proof."],native_stages:0};
}