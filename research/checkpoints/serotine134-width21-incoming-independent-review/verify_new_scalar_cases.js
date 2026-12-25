function runWidth21ScalarDiagnostics() {
  const checks=[], observations={};
  const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
  const q=(n)=>Math.floor(n/10), r=(n)=>n%10;
  const each=(limit,fn)=>{for(let x=0;x<=limit;x++)fn(x);};
  let failures=[],cases=0;
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){cases++;if(q(x+q(x+b))!==q(x+b))failures.push({x,b});}
  ck("repeated_center_fixed_point",failures.length===0,{tested:cases,failures});
  const largeZero=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){const y=r(x)+r(x+b);if(q(x+b)===1&&y>=16)largeZero.push({x,b,y});}
  ck("low_zero_large_support",largeZero.every(a=>a.x===18)&&largeZero.length===2,{solutions:largeZero});
  const largeOne=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(const y of [16,17])if(y+19===2*x+b)largeOne.push({x,b,y});
  ck("low_one_large_support",largeOne.length===2&&largeOne.every(a=>(a.x===17&&a.b===1)||(a.x===18&&a.b===0)),{solutions:largeOne,exhaustive_bound:"The equation with y in {16,17} and b in {0,1} implies x <= 18."});
  const afterFive=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(q(x+c)===b&&14===r(x)+r(5+b))afterFive.push({x,b,c});
  ck("growing_after_five_support",afterFive.every(a=>(a.x===9&&a.b===0&&a.c===0)||(a.x===18&&a.b===1))&&afterFive.length===3,{solutions:afterFive});
  const toNine=[],toEighteen=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(q(x+b)===0){const y=r(x+1)+r(x+b);if(y===9)toNine.push({x,b});if(y===18)toEighteen.push({x,b});}
  ck("twelve_tail_to_nine_includes_four",JSON.stringify(toNine)===JSON.stringify([{x:4,b:0},{x:9,b:0}]),{solutions:toNine});
  ck("twelve_tail_to_eighteen",JSON.stringify(toEighteen)===JSON.stringify([{x:8,b:1}]),{solutions:toEighteen});
  const center16=[],center16BeforeLast=[];
  let pCandidates=0,psCandidates=0,psvCandidates=0;
  for(let b=0;b<=1;b++)for(let p8=0;p8<=18;p8++)for(let p9=0;p9<=18;p9++){
    if(q(p8+b)!==1||q(p9+b)!==b)continue;pCandidates++;
    const s8=r(p8)+r(p8+b),s9=r(p9+q(p8))+r(p9+b);
    for(let c=0;c<=1;c++){
      if(q(s8+c)!==0||q(s9+c)!==c)continue;psCandidates++;
      const v8=r(s8+1)+r(s8+c),v9=r(s9+q(s8+1))+r(s9+c);
      for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){
        if(q(v8+e)!==d||q(v9+e)!==e||14!==r(v8)+r(5+d))continue;psvCandidates++;
        const R9=r(v9+q(v8))+r(v8+e);
        const row={p8,p9,s8,s9,v8,v9,b,c,d,e,R9};
        center16BeforeLast.push(row);if(R9===17)center16.push(row);
      }
    }
  }
  ck("center_sixteen_complete_constraints_impossible",center16.length===0,{pCandidates,psCandidates,psvCandidates,solutions:center16,finite_domain_reason:"For each b,c,e <= 1, floor((p9+b)/10)=b, floor((s9+c)/10)=c and floor((v9+e)/10)=e imply the missing ninth-coordinate upper bounds <=18; emitted sums also lie in [0,18].",before_last_constraint:center16BeforeLast});
  const center18=[];
  for(let s8=0;s8<=18;s8++)for(let s9=0;s9<=18;s9++)for(let c=0;c<=1;c++){
    if(q(s8+c)!==0||q(s9+c)!==c)continue;
    const v8=r(s8+1)+r(s8+c),v9=r(s9+q(s8+1))+r(s9+c);
    for(let d=0;d<=1;d++)for(let e=0;e<=1;e++)if(q(v8+e)===d&&q(v9+e)===e&&14===r(v8)+r(5+d)&&18===r(v9+q(v8))+r(v8+e))center18.push({s8,s9,v8,v9,c,d,e});
  }
  ck("center_eighteen_exact_V_profile",center18.length>0&&center18.every(a=>a.v8===9&&a.v9===9),{solutions:center18});
  const explicit16Branches=[];
  for(const v8 of [9,18])for(let s8=0;s8<=18;s8++)for(let s9=0;s9<=18;s9++)for(let c=0;c<=1;c++)for(let e=0;e<=1;e++){
    const v9=r(s9+q(s8+1))+r(s9+c),d=q(v8+e);
    if(d>1||q(s8+c)!==0||q(s9+c)!==c||v8!==r(s8+1)+r(s8+c)||q(v9+e)!==e||14!==r(v8)+r(5+d)||17!==r(v9+q(v8))+r(v8+e))continue;
    explicit16Branches.push({s8,s9,v8,v9,c,d,e});
  }
  ck("center_sixteen_two_predecessor_branches",JSON.stringify(explicit16Branches)===JSON.stringify([{s8:4,s9:4,v8:9,v9:8,c:0,d:0,e:0},{s8:8,s9:18,v8:18,v9:17,c:1,d:1,e:1}]),{solutions_before_P:explicit16Branches});
  const pSupports=explicit16Branches.map(z=>{const sols=[];for(let p8=0;p8<=18;p8++)for(let p9=0;p9<=18;p9++)for(let b=0;b<=1;b++)if(q(p8+b)===1&&q(p9+b)===b&&z.s8===r(p8)+r(p8+b)&&z.s9===r(p9+q(p8))+r(p9+b))sols.push({p8,p9,b});return {branch:z,pSolutions:sols};});
  ck("both_center_sixteen_branches_rejected_by_same_P",pSupports.every(a=>a.pSolutions.length===0),{branches:pSupports});
  const R={r8:14,low8:0,r9:18,r10:2*r(9+0)};R.low9=q(R.r8+R.low8);R.low10=q(R.r9+R.low9);R.low11=q(R.r10+R.low10);
  ck("center_eighteen_same_R_carry_contradiction",R.r10===18&&R.low9===1&&R.low10===1&&R.low11===1,{derived:R,required_upperR10_low11:0});
  const widths={P:20,S:20,V:20,R:21,Q:21};
  const cuts={P_upper8:widths.P-8,P_upper9:widths.P-9,P_upper10:widths.P-10,R_upper10:widths.R-10,center_reflection_9:widths.P-1-9};
  ck("same_row_center_cut_arithmetic",cuts.P_upper8===12&&cuts.P_upper9===11&&cuts.P_upper10===10&&cuts.R_upper10===11&&cuts.center_reflection_9===10,{widths,cuts});
  return {schema:"p196-width21-independent-scalar-diagnostics-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,scope:"Finite arithmetic diagnostics for the newly added scalar lemmas and their center-cut coupling. No Lean elaboration, native acceptance, orbit realization, or old-proof replay.",native_calls:0,original_payload_reads:0};
}
