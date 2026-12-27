function reviewHigh17ZeroForward(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[]; const ok=(p,name,detail)=>{if(!p)throw Error(name);checks.push({name,pass:true,detail:detail||null});};
 for(const x of input.files)U.exactPin(x.raw,x.pin,x.role);
 const build=JSON.parse(input.files.find(x=>x.role==="build_input").raw);
 const src=input.files.find(x=>x.role==="source").raw,audit=input.files.find(x=>x.role==="audit").raw;
 const meta=JSON.parse(input.files.find(x=>x.role==="metadata").raw),ledger=JSON.parse(input.files.find(x=>x.role==="ledger").raw);
 ok(meta.status==="SOURCE_ONLY_UNCOMPILED","source-only-status");
 const sig=U.signature(src,"high_seventeen_zero_forward_guard_profiles");
 ok(JSON.stringify(sig.names)===JSON.stringify(["f","L","hf","hRoom","hPrefix","hF7","hF8"]),"all-seven-public-inputs");
 ok(sig.header===meta.endpoints[0].header,"complete-public-header");
 ok(sig.returnType.includes("iterPairs f L 7=(N+1,s)"),"whole-same-pair-public-transport");
 const oldSource=input.files.find(x=>x.role==="old_source").raw;
 const normalizingInsertion="  change backOutput v (N+1) 8+10*backCarry v (N+1) 8=\n    v 8+backCarry v (N+1) 9 at hVBackEq\n";
 ok(src.includes(normalizingInsertion),"explicit-reflected-numeral-normalization");
 const inverse=src.replace(normalizingInsertion,"").replace("    iterPairs f L 7=(N+1,s) ∧ Admissible","    (iterPairs f L 7).1=N+1 ∧ Admissible").replace("  change iterPairs f L 7=(N+1,s) ∧ Admissible","  change (iterPairs f L 7).1=N+1 ∧ Admissible");
 ok(inverse===oldSource,"exact-transport-and-normalization-inverse");
 ok(audit.includes("P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard.high_seventeen_zero_forward_guard_profiles f L hf hRoom hPrefix hF7 hF8"),"full-imported-example");
 ok((src.match(/^theorem /gm)||[]).length===1,"one-public-endpoint");
 ok(!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(src.replace(/^#print axioms.*$/gm,"")),"no-unjustified-proof-escape");
 ok(!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(audit.replace(/^#print axioms.*$/gm,"")),"audit-no-proof-escape");
 ok(build.helpers.length===11&&build.helpers.every(h=>src.includes(h)),"eleven-prior-helper-bodies-literal");
 ok(meta.imports.join("|")==="P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture|P196.Direct196Nongrowth.Double","exact-import-context");
 ok(src.includes("GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth"),"prior-three-clock-supplier-reused");
 ok(src.includes("have hSeven : iterPairs f L 7=(N+1,s)"),"same-seven-step-chain");
 ok(src.includes("have hIndex7 : N+1-1-7=N+1-8")&&src.includes("have hIndex8 : N+1-1-8=N+1-9"),"same-guard-reflection-indices");
 ok(src.includes("have hVBack8 : backCarry v (N+1) 8=1")&&src.includes("have hS8Lower : 4≤s 8"),"seventh-guard-lower-bound-route");
 ok(src.includes("have hS8Cases : s 8=4 ∨ s 8=5 ∨ s 8=6"),"eighth-guard-three-projection");
 const fixed=[];
 for(const row of build.rows){
  for(const tail of [0,1]){
   const p=row.prefix,lo=[0],ba=Array(p.length+1).fill(0);ba[p.length]=tail;
   for(const x of p)lo.push(Math.floor((x+lo[lo.length-1])/10));
   for(let i=p.length-1;i>=0;i--)ba[i]=Math.floor((p[i]+ba[i+1])/10);
   const lowOut=p.map((x,i)=>x+lo[i]-10*lo[i+1]);
   const highOut=p.map((x,i)=>x+ba[i+1]-10*ba[i]);
   const next=lowOut.map((x,i)=>i===0?x+ba[0]:x+highOut[i-1]);
   ok(JSON.stringify(next)===JSON.stringify(row.out),"fixed-frame-"+row.name+"-boundary-"+tail,{prefix:p,next});
   ok(ba[0]===1&&ba.slice(0,9).every((x,i)=>x===row.back[i]),"fixed-clock-and-back-"+row.name+"-boundary-"+tail);
   fixed.push({name:row.name,boundary:tail,low:lo,back:ba,next});
  }
 }
 function guard(a,s,t){return a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));}
 const projections=[];
 for(const d of[0,1])for(const u of[0,1])for(const r of[0,1]){
  const s8=1+4*d+2*u+r;const tails=[];
  for(const sb9 of[0,1])for(const vb9 of[0,1]){
   const v8=2*s8+1+sb9,vb8=Math.floor((v8+vb9)/10);
   if(guard(14,1,vb8)&&guard(s8,1+sb9,vb9))tails.push([sb9,vb9]);
  }
  const allowed=tails.length>0;
  ok(allowed===([4,5,6].includes(s8)),"guard-projection-"+d+u+r,{s8,abstract_tail_bits:tails,physical_realization_claimed:false});
  projections.push({backs:[d,u,r],s8,allowed,abstract_tail_bits:tails});
 }
 ok(JSON.stringify(ledger.retained_cases)===JSON.stringify([[17,0]]),"fixed-high17-zero-input-only");
 return {schema:"p196-high17-zero-forward-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:8,
 source:H.textPin(src),audit:H.textPin(audit),complete_public_header:sig.header,explicit_inputs:sig.names,
 checks_detail:checks,fixed_frames:fixed,abstract_guard_projections:projections,
 findings_detail:["SAME nine-prefix F/A/E frames fix D7=8,D8=11.","Old D/U/R/Q helper bodies are reused exactly.","S7=14 and lowS7=lowS8=1 follow on the SAME seventh iterate.","S8 is affine in three physical ninth back carries.","S7 guard forces backV8=1 and S8>=4.","S8 guard excludes7/8; combined projection is4/5/6.","No abstract port is claimed physically or numerically realizable.","Only Lean native compilation plus full audits can promote this source."],
 native_calls:0,folded_word_census:0,prior_producer_replay:0,limitations:["This JavaScript check is not Lean compilation.","All new statements remain source-only.","P196 remains undecided."]};
}