function runFifthDiagnostic(){
 const rows=[];for(let b=0;b<2;b++)for(let h=0;h<2;h++)for(let f=0;f<2;f++)for(let g=0;g<2;g++)for(let z=0;z<2;z++)for(let w=0;w<=18;w++){
  if(Math.floor((3+9*b+h)/10)!==b||Math.floor((w+z)/10)!==h)continue;
  const v=(w+b)%10+(3+9*b+h)%10,u=v%10+4+f;
  if(f!==Math.floor((v+g)/10)||u<9)continue;
  rows.push({b,h,f,g,z,w,v,u});
 }
 const checks=[
 ["nonempty diagnostic",rows.length>0],
 ["all middle fifths5..9",rows.every(r=>5<=r.v&&r.v<=9)],
 ["same source fifth balance",rows.every(r=>r.w===r.v-3+9*r.h)],
 ["same low fifth carry",rows.every(r=>Math.floor((r.w+r.b)/10)===r.h)],
 ["both original b cases retained",[0,1].every(b=>rows.some(r=>r.b===b))],
 ["both reflected h cases retained",[0,1].every(h=>rows.some(r=>r.h===h))],
 ["lower endpoint5 survives",rows.some(r=>r.v===5)],
 ["upper endpoint9 survives",rows.some(r=>r.v===9)],
 ["source fifth10 excluded",rows.every(r=>r.w!==10)]];
 return{schema:"p196.low16840.fifth_diagnostic.v1",status:"FINITE_SCALAR_EVIDENCE_ONLY",rows,checks:checks.map(([name,pass])=>({name,pass})),passed:checks.filter(r=>r[1]).length,failed:checks.filter(r=>!r[1]).length,native_actions:0,actual_orbit_occurrence_claimed:false};
}