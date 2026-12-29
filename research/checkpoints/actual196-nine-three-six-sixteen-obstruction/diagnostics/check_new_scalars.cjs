function runNineThreeSixSixteenScalars(){
  const rows=[];
  const ng=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
  const cells=[
    ["ng_zero_one_three",0,1,3,11,1,1],
    ["ng_one_one_six",1,1,6,12,1,1],
    ["ng_one_one_sixteen",1,1,16,17,1,1],
    ["ng_zero_one_twelve",0,1,12,16,1,0],
    ["ng_one_zero_seventeen",1,0,17,8,0,0],
    ["ng_zero_one_sixteen",0,1,16,18,1,0]
  ];
  for(const [name,lo,hi,y,wantX,wantL,wantH] of cells){
    const r={name,assignments:0,eligible:0,counterexamples:[]};
    for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
      r.assignments++;if(!ng(x,lo,hi,y,l,h))continue;r.eligible++;
      if(x!==wantX||l!==wantL||h!==wantH)r.counterexamples.push({x,lo,hi,y,l,h});
    }rows.push(r);
  }
  for(const [name,target,head,base] of [
    ["growing_four_eleven_second",11,13,7],
    ["growing_two_five_second",5,11,3]
  ]){
    const r={name,assignments:0,eligible:0,counterexamples:[]};
    for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){
      r.assignments++;
      if(u!==Math.floor((x+v)/10)||target!==(x+1)%10+(head+u)%10)continue;r.eligible++;
      if(x!==base+9*u||Math.floor((x+1)/10)!==u)r.counterexamples.push({x,u,v});
    }rows.push(r);
  }
  const r={name:"growing_four_eleven_third",assignments:0,eligible:0,counterexamples:[]};
  for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)for(let w=0;w<=1;w++){
    r.assignments++;
    if(v!==Math.floor((x+w)/10)||12!==(x+u)%10+(7+9*u+v)%10)continue;r.eligible++;
    if(x!==5+9*v||Math.floor((x+u)/10)!==v)r.counterexamples.push({x,u,v,w});
  }rows.push(r);
  return {schema:"p196-new-scalar-diagnostic-v1",assertions:rows.length,assignments:rows.reduce((s,r)=>s+r.assignments,0),eligible:rows.reduce((s,r)=>s+r.eligible,0),counterexamples:rows.reduce((s,r)=>s+r.counterexamples.length,0),rows,qualification:"Finite diagnostics of nine new scalar assertions only; not Lean or global orbit evidence. No accepted or earlier suite is executed."};
}
if(typeof module!=='undefined')module.exports={runNineThreeSixSixteenScalars};
