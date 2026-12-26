function checkNineTwoSevenScalars(){
 const cell=(x,lo,hi,y,a,z)=>x<=18&&a<=1&&z<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+z)/10)&&y+10*(a+hi)===2*x+lo+z;
 const families=[],bad=[];let assignments=0;
 for(const kind of ["second","third","fourth"]){
   const solutions=[];let count=0;
   for(let b=0;b<=1;b++)for(let c=0;c<=(kind==="second"?0:1);c++)for(let e=0;e<=(kind==="fourth"?1:0);e++)
   for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let z=0;z<=1;z++){
    count++;assignments++;let lo,hi,y,want;
    if(kind==="second"){lo=0;hi=1;y=2+5*b;want=[11+2*b,1,b];}
    if(kind==="third"){lo=1;hi=b;y=2+10*(1-b)+5*c;want=[5+5*b+3*c,b,1-c];}
    if(kind==="fourth"){lo=b;hi=1-c;y=2+b+10*(1-c)+(5-b)*e;want=[1+15*(1-c)+2*e,1-c,e*(1-b)];}
    if(!cell(x,lo,hi,y,a,z))continue;
    const row={b,c,e,x,a,z};solutions.push(row);
    if(JSON.stringify([x,a,z])!==JSON.stringify(want))bad.push({kind,...row,want});
   }
   families.push({kind,assignments:count,solutions});
 }
 const chains=[];
 for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let e=0;e<=1;e++){
   const q=[9,2+5*b,2+10*(1-b)+5*c,2+b+10*(1-c)+(5-b)*e];
   const p=[4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e],low=[0,0,1,b,1-c],high=[0,1,b,1-c,e*(1-b)];
   const local=q.map((y,i)=>cell(p[i],low[i],high[i],y,low[i+1],high[i+1]));
   if(local.some(v=>!v))bad.push({kind:"chain",b,c,e,q,p,low,high,local});
   chains.push({b,c,e,target:q,predecessor:p,low,high,all_four_cells_pass:local.every(Boolean)});
 }
 return {schema:"p196-nine-two-seven-local-scalar-sanity-v1",status:bad.length?"FAIL":"PASS",bounds:"Second: b=0..1; third: b,c=0..1; fourth: b,c,e=0..1; x=0..18,a,z=0..1. All8 full4-cell projections also checked.",predicate:"x<=18 && a,z<=1 && a=floor((x+lo)/10) && hi=floor((x+z)/10) && y+10*(a+hi)=2*x+lo+z",scalar_assignments:assignments,chain_cell_checks:32,families,chains,counterexamples:bad,claim:"Finite local sanity only; not a Lean proof, actual occurrence or branch exclusion.",native_executions:0};
}
