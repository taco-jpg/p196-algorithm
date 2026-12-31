export function checkCoupledFifths(){
 const oldest=[],coupled=[],thin=[],counterexamples=[];
 for(let E=0;E<=18;E++)for(let c=0;c<=1;c++)for(let f=0;f<=1;f++)for(let g=0;g<=19;g++){
  if(c===0&&f!==0)continue;
  if(f!==Math.floor((E+g)/10))continue;
  const V=(E+c)%10+(9+9*c+f)%10;
  if(V>9)continue;
  const left=V===9&&E===9*f,right=c===1&&f===0&&E===9&&g===0&&V===8;
  const base={E,c,f,g,V,left,right,physical_g:g<=1};
  oldest.push(base);if(!left&&!right)counterexamples.push({claim:"oldest_fifth_choices",...base});
  for(let h=0;h<=1;h++)for(let k=0;k<=1;k++){
   if(Math.floor((V+h)/10)!==0)continue;
   const U=(V+1)%10+(V+h)%10;
   if(Math.floor((U+k)/10)!==1)continue;
   const X=U%10+(U+k)%10;
   const row={E,c,f,g,V,h,U,k,X,physical_g:g<=1};
   coupled.push(row);
   if(!(X===9||(14<=X&&X<=17)))counterexamples.push({claim:"coupled_fifth_gap",...row});
  }
 }
 for(let source=0;source<=18;source++)for(let far5=0;far5<=19;far5++){
  if(!(source===9||(14<=source&&source<=17)))continue;
  if(Math.floor((source+far5)/10)!==0)continue;
  const low5=Math.floor((source+1)/10),current=(source+1)%10+(source+far5)%10;
  const row={source,far5,low5,current};
  thin.push(row);if(source!==9||far5!==0||low5!==1||current!==9)counterexamples.push({claim:"thin_outgoing",...row});
 }
 const summary={oldest_full_g_rows:oldest.length,oldest_physical_g_rows:oldest.filter(r=>r.physical_g).length,coupled_full_g_rows:coupled.length,coupled_physical_g_rows:coupled.filter(r=>r.physical_g).length,outputs:[...new Set(coupled.map(r=>r.X))].sort((a,b)=>a-b),physical_outputs:[...new Set(coupled.filter(r=>r.physical_g).map(r=>r.X))].sort((a,b)=>a-b),thin_rows:thin.length,counterexamples:counterexamples.length};
 return {schema:"p196.51514-coupled-fifth.bounded-independent-scalar.v1",summary,oldest,coupled,thin,counterexamples,native_actions:0};
}
