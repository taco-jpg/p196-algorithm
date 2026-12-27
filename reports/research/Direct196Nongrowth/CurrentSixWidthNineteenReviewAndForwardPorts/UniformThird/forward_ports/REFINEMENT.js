return function refineWithForwardPorts(data) {
 const rows=[];
 for(let index=0;index<data.column7.rows.length;index++){
  const r=data.column7.rows[index],z=r.six.M6;if(z!==8&&z!==17)continue;
  const lowM7=z===8?0:1,expectedBackM6=z===8?0:1;
  for(let backM8=0;backM8<=1;backM8++){
   const backM7=Math.floor((r.M7+backM8)/10);
   if(Math.floor((z+backM7)/10)!==expectedBackM6)continue;
   const K7=(r.M7+lowM7)%10+(z+backM7)%10;
   for(let backK8=0;backK8<=1;backK8++){
    if(Math.floor((K7+backK8)/10)!==0)continue;
    const J7=(K7+1)%10+(K7+backK8)%10;
    for(let backJ8=0;backJ8<=1;backJ8++){
     if(Math.floor((J7+backJ8)/10)!==1)continue;
     const C7=J7%10+(J7+backJ8)%10;
     for(let backC8=0;backC8<=1;backC8++){
      if(Math.floor((C7+backC8)/10)!==1)continue;
      const B7=(C7+1)%10+(C7+backC8)%10;
      rows.push({index,prior:r,backM8,backM7,K7,backK8,J7,backJ8,C7,backC8,B7});
     }
    }
   }
  }
 }
 const checks=rows.map((a,i)=>{const r=a.prior,z=r.six.M6;let good;
  if(z===8)good=r.six.X6===12&&r.six.W6===2&&r.six.V6===6&&r.six.S6===13&&r.W7===9&&r.V7===9&&r.S7===9&&r.M7===0&&r.X7===6+9*r.six.back7.X&&a.K7===8;
  else good=z===17&&r.six.X6===9&&r.six.W6===9&&r.six.V6===9&&r.six.S6===18&&
   ((r.X7===10&&r.W7===0&&r.V7===2&&r.S7===4&&(r.M7===9||r.M7===10))||
    (r.X7===11&&r.W7===1&&r.V7===4&&r.S7===9&&r.M7===9))&&
   (r.M7!==10||(a.K7===9&&a.J7===9&&a.C7===9&&a.B7===0&&a.backK8===0&&a.backJ8===1&&a.backC8===1));
  return{row:i,passed:good};
 });
 if(checks.some(x=>!x.passed))throw Error("Corrected forward-port frontier failed");
 return {schema:"p196-group3-forward-fifteen-local-refinement-v2",status:"CONDITIONAL_DATA_ONLY_LEAN_CONSTRUCTION_ACTIVE",original_data:"82e8b7435855b453290ac086300f1a5c221cb0bf",assumed_forward_interface:"K6=14,J6=C6=9,B6=0; back7(K,J,C)=(0,1,1); either M6=8/backM6=0/lowM7=0 or M6=17/backM6=1/lowM7=1. This common necessity is being formalized by Direct.",new_constraints:"Actual M→K grow and K→J→C→B nongrow column7 emissions with all four new reflected carry8 bits free.",checks_passed:checks.length,checks,rows,counts:{all:rows.length,M6_8:rows.filter(r=>r.prior.six.M6===8).length,M6_17:rows.filter(r=>r.prior.six.M6===17).length,distinct_prior_rows:new Set(rows.map(r=>r.index)).size},qualification:"Complete only for the stated local equations. No whole-word realization, actual196 occurrence, new inverse graph or native verification is asserted. The failed earlier M17 elimination is preserved separately."};
};