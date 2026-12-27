function runSpatialMomentLedger(input) {
 const started=Date.now(); const rows=input.rows,w=input.width;
 if(w!==23||rows.length!==240||input.modulus!==9) throw Error("FIXED_SCOPE");
 const mod=(x,m)=>((x%m)+m)%m, resultRows=[], affine=[];
 function bounds(total,cap,positions) {
  if(!Number.isInteger(total)||total<0||total>cap*positions.length)return null;
  const fill=ps=>{let n=total,v=0;for(const p of ps){const z=Math.min(cap,n);v+=p*z;n-=z;}if(n)throw Error("CAPACITY");return v;};
  return [fill(positions),fill([...positions].reverse())];
 }
 const positions=Array.from({length:w},(_,i)=>i);
 const J=rows.map(r=>{const odd=r.odd_width_charge.odd_mass;const j=11*r.mass;return j+mod(odd-j,2);});
 let A=0n,B=0n;let attempts=0;
 for(let t=0;t<240;t++){
  if(Date.now()-started>input.bounds.wall_ms)throw Error("WALL_LIMIT");
  const r=rows[t],next=rows[(t+1)%240],g=t%2===0?1:0,a=t%4===0?1:0;
  const scalar=input.scalar_stock[t%6],c=scalar>=10?1:0,d=(scalar+c)%10;
  const cut=Math.floor((t+3)/4),external=input.left_rows[(t+1)%8][cut%20];
  const h=r.debit-g*d-a*external;
  const pad=(input.left_rows[t%8][(cut+19)%20]+h)%10;
  const l=r.credit-g*pad-2*a*d;
  if(![0,1].includes(h)||![0,1].includes(l))throw Error("BOUNDARY_PORT");
  const coefficient=(2*a-g)*d;
  const constant=r.low_carry-r.high_carry+(1-g)*(h-c)+g*r.mass-a*r.next_mass;
  A=2n*A+BigInt(coefficient);B=2n*B+BigInt(constant);
  affine.push({phase:t,coefficient,constant,A_mod9:Number((A%9n+9n)%9n),B_mod9:Number((B%9n+9n)%9n)});
  const e=r.odd_width_charge.even_mass,o=r.odd_width_charge.odd_mass;
  const eb=bounds(e,18,positions.filter(i=>i%2===0)),ob=bounds(o,18,positions.filter(i=>i%2===1));
  if(!eb||!ob||J[t]<eb[0]+ob[0]||J[t]>eb[1]+ob[1]||mod(J[t]-o,2)!==0)throw Error("ROW_MOMENT_BOUND");
  let found=null;
  for(let KL=0;KL<=w&&!found;KL++){
   const KH=r.carry-KL;
   if(KL<c||KL>w-1+c||KH<h||KH>w-1+h)continue;
   const U=r.mass+l-c-9*KL,V=r.mass+c-h-9*KH;
   const ub=bounds(U,9,positions),vb=bounds(V,9,positions);if(!ub||!vb)continue;
   const numerator=2*J[t]+KL+(1-g)*h+2*a*w*d+g*r.mass-J[(t+1)%240]-a*r.next_mass-(1-g)*c-(1+9*g)*KH-g*w*d;
   if(numerator<0||numerator%9!==0)continue;
   const M=numerator/9;
   const lcb=bounds(KL-c,1,positions.slice(0,-1)),hcb=bounds(KH-h,1,positions.slice(1));
   if(!lcb||!hcb)continue;
   const lowBounds=lcb.map(v=>v+(w-1)*c),highBounds=hcb;
   for(let ML=lowBounds[0];ML<=lowBounds[1];ML++){
    attempts++;
    const MH=M-ML;if(MH<highBounds[0]||MH>highBounds[1])continue;
    const JU=J[t]-9*ML+KL-w*c;
    const JV=J[t]-9*MH-KH+h+(w-1)*c;
    if(JU<ub[0]||JU>ub[1]||JV<vb[0]||JV>vb[1])continue;
    const lhs=J[(t+1)%240]+a*r.next_mass+9*M+(1-g)*c+(1+9*g)*KH+g*w*d;
    const rhs=2*J[t]+KL+(1-g)*h+2*a*w*d+g*r.mass;
    if(lhs!==rhs||U+c+9*KL!==r.mass+l||V+h+9*KH!==r.mass+c)throw Error("IDENTITY");
    found={low_carry:KL,high_carry:KH,low_carry_moment:ML,high_carry_moment:MH,total_carry_moment:M,low_digit_sum:U,high_digit_sum:V,low_digit_moment:JU,high_digit_moment:JV,low_carry_moment_bounds:lowBounds,high_carry_moment_bounds:highBounds,low_digit_moment_bounds:ub,high_digit_moment_bounds:vb,balanced_lhs:lhs,balanced_rhs:rhs};
    break;
   }
  }
  resultRows.push({phase:t,mass:r.mass,next_mass:r.next_mass,carry:r.carry,low_inlet:l,high_exit:h,scalar_carry:c,scalar_digit:d,clock:g,advance:a,row_moment:J[t],next_row_moment:J[(t+1)%240],row_moment_bounds:[eb[0]+ob[0],eb[1]+ob[1]],odd_mass:o,extension:found});
 }
 const am=Number((A%9n+9n)%9n),bm=Number((B%9n+9n)%9n);
 const widthResidues=Array.from({length:9},(_,i)=>i).filter(i=>mod(am*i+bm,9)===0);
 const output={schema:"p196-spatial-moment-ledger-result-v1",status:"COMPLETE",scope:"INTEGER_ONLY_FIRST_MOMENT_RELAXATION",phase_count:240,width:w,unchanged_original_split:{low_carry:11,affine_A:A.toString(),affine_B:B.toString(),A_mod9:am,B_mod9:bm,compatible_width_residues:widthResidues},bounded_extension:{complete:resultRows.every(r=>r.extension!==null),missing_phases:resultRows.filter(r=>!r.extension).map(r=>r.phase),phase_rows:resultRows},affine,attempts,physical_evaluations:0,native_invocations:0,limitation:input.limitation};
 const raw=JSON.stringify(output)+"\n";if(raw.length>input.bounds.max_result_bytes)throw Error("OUTPUT_LIMIT");if(Date.now()-started>input.bounds.wall_ms)throw Error("FINALIZATION_WALL_LIMIT");
 return output;
}
