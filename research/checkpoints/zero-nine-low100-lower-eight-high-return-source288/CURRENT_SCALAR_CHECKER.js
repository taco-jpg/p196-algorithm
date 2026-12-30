function runCurrentLowerEightScalarChecks(){
 const rows=[];
 const push=(kind,input,hypothesis,conclusion)=>rows.push({kind,input,hypothesis,conclusion,pass:!hypothesis||conclusion});
 for(let base=0;base<=8;base++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  const t=(base+10)%10+(base+10+a)%10;
  const hyp=Math.floor((t+b)/10)===1;
  push("matched_high_return_rows",{base,a,b,t},hyp,base>=4&&t===2*base+a);
 }
 for(let b=0;b<=1;b++){
  const t=9%10+(9+1)%10,r=(t+1)%10+(t+b)%10;
  push("lower_nine_rows",{b,t,r},Math.floor((t+b)/10)===1,t===9&&r===0&&b===1);
 }
 for(let bit=0;bit<=1;bit++)push("zero_reflected_impossible",{bit},true,Math.floor(bit/10)!==1);
 for(let base=4;base<=8;base++)for(let bit=0;bit<=1;bit++)
  push("high_base_not_head",{base,bit,p:base+9*bit},true,base+9*bit!==10);
 for(let c=0;c<=1;c++)push("lower_eight_q_reflected",{c,q:14+c},14+c===15,c===1);
 return {schema:"p196-same285-lower8-new-closed-scalar-cells-v1",cells:rows.length,applicable:rows.filter(r=>r.hypothesis).length,failures:rows.filter(r=>!r.pass),rows,qualification:"Only new closed Nat implications in this candidate. Copied285/280 scalar suites were not rerun. These cells are not full trajectories; finite existence is supplied by the accepted LowerReturn theorem and the new proof transports its exact witness."};
}
