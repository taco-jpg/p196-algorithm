return function minimalForwardCut(data) {
 const rows=[];
 for(let index=0;index<data.column7.rows.length;index++){
  const r=data.column7.rows[index],z=r.six.M6;
  if(z!==8&&z!==17)continue;
  const lowM7=z===8?0:1;
  for(let backM8=0;backM8<=1;backM8++){
   const backM7=Math.floor((r.M7+backM8)/10);
   const backM6=Math.floor((z+backM7)/10);
   const K7=(r.M7+lowM7)%10+(z+backM7)%10;
   for(let backK8=0;backK8<=1;backK8++){
    if(Math.floor((K7+backK8)/10)!==0)continue;
    rows.push({index,prior:r,lowM7,backM8,backM7,backM6,K7,backK8});
   }
  }
 }
 const checks=rows.map((a,i)=>{
  const r=a.prior,z=r.six.M6;
  const good=z===8?
   r.six.X6===12&&r.six.W6===2&&r.six.V6===6&&r.six.S6===13&&r.W7===9&&r.V7===9&&r.S7===9&&r.M7===0&&a.K7===8&&r.X7===6+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1:
   r.six.X6===9&&r.six.W6===9&&r.six.V6===9&&r.six.S6===18&&((r.X7===10&&r.W7===0&&r.V7===2&&r.S7===4&&(r.M7===9||r.M7===10))||(r.X7===11&&r.W7===1&&r.V7===4&&r.S7===9&&r.M7===9))&&(r.M7!==9||a.K7===7+a.backM8)&&(r.M7!==10||a.K7===9);
  return {row:i,pass:good};
 });
 return {schema:"p196-group3-minimal-forward-seventh-data-v1",status:checks.every(c=>c.pass)?"PASS_LOCAL_DATA":"LOCAL_CLAIM_FAILURE",input:"82e8b7435855b453290ac086300f1a5c221cb0bf",interface:"M6=8 or17; carry M6=1; admissible M/K; growing M-to-K at column7; backCarry K7=0. No J/C column7 premise.",rows,checks,counts:{all:rows.length,M8:rows.filter(a=>a.prior.six.M6===8).length,M17:rows.filter(a=>a.prior.six.M6===17).length,distinct_prior:new Set(rows.map(a=>a.index)).size},qualification:"Conditional local arithmetic only; no full-word realization or native verification."};
};