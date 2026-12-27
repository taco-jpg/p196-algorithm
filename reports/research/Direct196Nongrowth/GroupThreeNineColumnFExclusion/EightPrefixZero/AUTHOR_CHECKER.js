"use strict";
function review(input){
 const B=input.build_input;
 const H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser+";return {decl,compact,topAt,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=P.compact;
 const check=(id,ok,evidence)=>{rows.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(input.files))check("artifact-"+k,same(pin(x.raw),x.pin),x.pin);
 const source=input.files.source.raw,audit=input.files.audit.raw,metadata=JSON.parse(input.files.endpoints.raw),ledger=JSON.parse(input.files.ledger.raw);
 function block(raw,marker){
  const start=raw.indexOf(marker);if(start<0)throw Error(marker);
  const next=raw.slice(start+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);
  return(next<0?raw.slice(start):raw.slice(start,start+1+next)).trim();
 }
 check("foundation-only-import",same(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]),B.imports);
 check("normalization-namespace-open",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"iterPairs resolution");
 for(const name of B.helperNames){
  const supplied=block(source,"private theorem "+name),prior=block(B.dependencies.prior_zero.raw,"private theorem "+name);
  check("literal-helper-"+name,supplied===prior&&supplied===B.helpers[name],pin(supplied));
 }
 function actualFrame(q,epsilon){
  const low=[0],back=Array(q.length+1).fill(0);back[q.length]=epsilon;
  for(let i=0;i<q.length;i++)low.push(Math.floor((q[i]+low[i])/10));
  for(let i=q.length-1;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
  const clock=back[0],out=q.map((v,i)=>
   (v+low[i])%10+(clock===0?(v+back[i+1])%10:i===0?1:(q[i-1]+back[i])%10));
  return{low,back,clock,out};
 }
 const frameFindings=[];
 for(let ri=0;ri<B.rows.length;ri++){
  const r=B.rows[ri],body=block(source,"private theorem "+r.name),l=ledger.frames[ri];
  check(r.name+"-literal-prefix",body.includes("= ["+r.prefix.join(", ")+"])"),r.prefix);
  check(r.name+"-minimum-room",body.includes("(hL : "+r.hL+" ≤ L)"),r.hL);
  check(r.name+"-ledger",same(l.prefix,r.prefix)&&same(l.back,r.back)&&same(l.out,r.out),l);
  const accepted=[];
  for(let epsilon=0;epsilon<2;epsilon++){
   const a=actualFrame(r.prefix,epsilon);
   if(r.name==="frame_F_eight"&&a.back[6]!==0)continue;
   if(r.name==="frame_U_seven"&&epsilon!==1)continue;
   accepted.push({epsilon,...a});
   check(r.name+"-clock-"+epsilon,a.clock===r.grow,{epsilon,clock:a.clock});
   for(let i=0;i<r.prefix.length+1;i++)
    check(r.name+"-low-"+epsilon+"-"+i,a.low[i]===l.low[i],{i,value:a.low[i]});
   for(let i=0;i<r.back.length;i++)
    check(r.name+"-back-"+epsilon+"-"+i,a.back[i]===r.back[i],{i,value:a.back[i]});
   for(let i=0;i<r.out.length;i++)
    check(r.name+"-emission-"+epsilon+"-"+i,a.out[i]===r.out[i],{i,value:a.out[i]});
  }
  check(r.name+"-nonempty-actual-bit-projection",accepted.length>0,accepted.map(a=>a.epsilon));
  for(let i=0;i<r.out.length;i++){
   check(r.name+"-typed-emission-proof-"+i,
    body.includes("have hy"+i+" : nextColumns q L "+i+" = "+r.out[i]+" := by")&&
    (i===0&&r.grow?body.includes("next_column_overflow_outer"):
     body.includes("change nextColumns q L "+i+" + 10 *")),
    "Explicit Foundation balance; no large normalization tactic.");
  }
  check(r.name+"-all-admissibility-width-fields",
   body.includes("NormalizationBridge.admissible_next q L hq")&&body.includes("rw [hWidth] at he")&&body.includes("exact ⟨hClock, hWidth, hNext,"),
   "No independent successor row is introduced.");
  frameFindings.push({name:r.name,accepted_boundary_bits:accepted.map(a=>a.epsilon),out:r.out});
 }
 const d=B.rows.find(x=>x.name==="frame_D_eight");
 for(let epsilon=0;epsilon<2;epsilon++){
  const fr=actualFrame(d.prefix,epsilon);
  check("D-to-U-seventh-lower-"+epsilon,fr.out[7]===16+epsilon&&fr.out[7]>=16,{epsilon,U7:fr.out[7]});
 }
 check("actual-U7-lower-bound-propagated",B.fragments.mainProof.includes("hUPrefix,hU7")&&B.fragments.mainProof.includes("hUPrefix hU7"),"The U7 bound is derived, then supplied to its reflected high-carry point.");
 const u=B.rows.find(x=>x.name==="frame_U_seven");
 check("U-back7-is-derived-from-large-coefficient",u.specialBack[7].includes("back_high q L 7 hq"),"16<=U7 implies backU7=1.");
 const s=B.rows.find(x=>x.name==="frame_S_five");
 for(let epsilon=0;epsilon<2;epsilon++){
  const fr=actualFrame(s.prefix,epsilon);
  check("S-to-T-fifth-interval-"+epsilon,fr.out[4]===11+epsilon,{epsilon,T4:fr.out[4]});
 }
 const terminalCases=[];
 for(let t4=11;t4<=12;t4++)for(let epsilon=0;epsilon<2;epsilon++){
  const fr=actualFrame([4,9,9,9,t4],epsilon);
  check("T-bound-clock-"+t4+"-"+epsilon,fr.clock===0,{t4,epsilon});
  check("T-to-W-first-four-"+t4+"-"+epsilon,same(fr.out.slice(0,4),[9,9,9,9]),fr.out);
  check("T-to-W-fifth-bound-"+t4+"-"+epsilon,fr.out[4]===2*t4+epsilon-20&&fr.out[4]<=5,{t4,epsilon,W4:fr.out[4]});
  terminalCases.push({t4,epsilon,...fr});
 }
 for(let w4=0;w4<=5;w4++)for(let epsilon=0;epsilon<2;epsilon++){
  const fr=actualFrame([9,9,9,9,w4],epsilon);
  check("W-terminal-no-growth-"+w4+"-"+epsilon,fr.clock===0,{w4,epsilon,back:fr.back});
 }
 check("manual-T-bound-block",block(source,"private theorem frame_T_bounded")===B.fragments.frameT.trim(),pin(B.fragments.frameT));
 check("manual-W-bound-block",block(source,"private theorem frame_W_small")===B.fragments.frameW.trim(),pin(B.fragments.frameW));
 const names=["q_five_prefix_three_nongrowth","q_fourteen_prefix_three_nongrowth","eight_prefix_back_zero_future"];
 const decls=names.map(n=>P.decl(source,"theorem "+n));
 check("public-count-three",(source.match(/^theorem /gm)||[]).length===3,names);
 check("public-arity-5-5-6",same(decls.map(x=>x.names.length),[5,5,6]),decls.map(x=>x.names));
 const domain0=decls[0].groups;
 check("q5-exact-prefix-only",C(domain0.at(-1).type)==="[q0,q1,q2,q3,q4]=[11,2,7,16,17]",domain0.at(-1).type);
 check("q5-no-sixth-coefficient-premise",!decls[0].domain.includes("q 5")&&!decls[0].domain.includes("backCarry"),decls[0].domain);
 check("q5-complete-width-and-clock-result",C(decls[0].result).includes("carryqL=1∧nextWidthqL=N∧AdmissibleNs∧carrysN=0∧nextWidthsN=N∧AdmissibleNt∧carrytN=0∧nextWidthtN=N∧AdmissibleNw∧carrywN=0"),decls[0].result);
 check("q5-retains-only-bounded-tail",C(decls[0].result).includes("(11≤t4∧t4≤12)")&&C(decls[0].result).endsWith("w4≤5"),"No fixed T4/W4 or Q5 is assumed.");
 check("q5-whole-composition",decls[0].body.trim()===B.fragments.q5Proof.trim(),pin(decls[0].body));
 check("q14-exact-six-prefix",C(decls[1].groups.at(-1).type)==="[q0,q1,q2,q3,q4,q5]=[11,2,7,16,17,14]",decls[1].groups.at(-1).type);
 check("q14-no-seventh-premise",!decls[1].domain.includes("q 6"),decls[1].domain);
 check("q14-retains-q5-whole-result",decls[1].result===decls[0].result+" ∧ s 5=13",pin(decls[1].result));
 for(let epsilon=0;epsilon<2;epsilon++){
  const fr=actualFrame([11,2,7,16,17,14],epsilon);
  check("q14-actual-fifth-"+epsilon,fr.clock===1&&fr.out[5]===13,{epsilon,low:fr.low,back:fr.back,S:fr.out});
 }
 check("q14-literal-Q5-supply",decls[1].body.includes("xs.take 5")&&decls[1].body.includes("q_five_prefix_three_nongrowth q L hq (by omega) hFive"),"Same q/L, first five of its exact six prefix.");
 check("q14-explicit-fifth-balance",decls[1].body.includes("change s 5+10*(carry q 6+backCarry q L 4)=")&&decls[1].body.includes("rw [hp5,hp4,hl6,hb4,hl5,hb5] at he"),"Actual outgoing/reflected carry values.");
 check("main-original-six-arguments",same(decls[2].names,["f","L","hf","hL","hp","hBack6"]),decls[2].names);
 check("main-exact-eight-prefix",C(decls[2].groups[4].type)==="[f0,f1,f2,f3,f4,f5,f6,f7]=[18,16,13,5,17,6,9,9]",decls[2].groups[4].type);
 check("main-actual-back-six-zero",C(decls[2].groups[5].type)==="backCarryfL6=0",decls[2].groups[5].type);
 check("main-no-index-eight-tail-input",!decls[2].domain.includes("f 8")&&!decls[2].domain.includes("∀"),decls[2].domain);
 check("main-whole-six-and-seven-iterates",C(decls[2].result).includes("(iterPairsfL6).1=L+3")&&C(decls[2].result).includes("(iterPairsfL7).1=L+4"),decls[2].result);
 check("main-complete-three-clocks",C(decls[2].result).includes("carry(iterPairsfL7).2(L+4)=0∧carry(nextColumns(iterPairsfL7).2(L+4))(L+4)=0∧carry(nextColumns(nextColumns(iterPairsfL7).2(L+4))(L+4))(L+4)=0"),"Three clocks of literal iterPairs7 and its successors.");
 check("main-fifth-thirteen",C(decls[2].result).endsWith("(iterPairsfL7).25=13"),"(iterPairs f L 7).2 5=13");
 check("main-same-six-transport",decls[2].body.includes("have hSix : iterPairs f L 6=(L+3,q)")&&decls[2].body.includes("simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]"),"Same chain, no function extensionality.");
 check("main-same-seven-transport",decls[2].body.includes("have hSeven : iterPairs f L 7=(L+4,s)")&&decls[2].body.includes("simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]"),"Same q/S; exact growth widths.");
 check("main-final-constructor",decls[2].body.includes("rw [hSix,hSeven]")&&decls[2].body.includes("exact ⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hS5⟩"),"All nine public fields are supplied.");
 const foundation=B.dependencies.Foundation.raw;
 for(const n of ["carry_bounded","folded_carry_transition","back_column_equation","output_bounded","next_column_overflow_interior","next_column_no_overflow","next_column_overflow_outer","admissible_next","iterPairs"])
  check("Foundation-public-api-"+n,new RegExp("\\b(?:theorem|def) "+n+"\\b").test(foundation),n);
 check("width-chain-exact",same(ledger.stage_widths,["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"]),ledger.stage_widths);
 check("clock-chain-exact",same(ledger.clock,[1,1,1,0,0,0,1,0,0,0]),ledger.clock);
 for(let i=0;i<decls.length;i++){
  const e=metadata.endpoints[i],d=decls[i];
  check("complete-metadata-type-"+i,e.complete_type==="∀ "+d.domain+", "+d.result,e.arguments);
  check("complete-literal-imported-audit-"+i,audit.includes("example : "+e.complete_type+" := @"+e.fully_qualified_name),pin(e.complete_type));
  check("target-axiom-query-"+i,audit.includes("#print axioms "+e.fully_qualified_name),e.fully_qualified_name);
 }
 check("single-audit-import",audit.startsWith("import "+B.module+"\n"),B.module);
 check("audit-three-full-types",(audit.match(/^example /gm)||[]).length===3,[5,5,6]);
 check("source-no-holes-custom-axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(P.trimComments(source)),"Static tokens only; native axioms pending.");
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("unchanged-option-"+opt,source.includes("set_option "+opt)&&audit.includes("set_option "+opt),opt);
 check("metadata-source-pin",same(metadata.source,input.files.source.pin),metadata.source);
 check("metadata-audit-pin",same(metadata.audit,input.files.audit.pin),metadata.audit);
 check("diagnostic-not-imported",!source.includes("analyze")&&!source.includes("DoubleLowGuard")&&!source.includes("Root")&&!source.includes("EXPLORATION"),"No finite graph, prefix-state checker or actual196 assumption is used.");
 check("two-builds-equal",input.two_builds_exact===true,"Complete generated source/audit/metadata/ledger/note matched.");
 const findings=[
  "The zero-back supplier needs exactly eight F coefficients; no coefficient at index8 or later is supplied.",
  "The actual F-back6=0 propagates through the known F6/F7 nines only.",
  "A6=15,A7=18 force E6=11,E7=15 and D6=1,D7=8 at the same indices.",
  "D7=8 yields U7>=16 without a guessed tail; its actual reflected carry is therefore1.",
  "The actual U/R steps force R6=7 and then Q5=14.",
  "The generic Q-prefix5 point supplies all three later nongrowth clocks without fixing Q5 or Q6.",
  "The T4 interval11..12 and W4<=5 are sufficient to propagate outer zero through four nines.",
  "The six-prefix Q14 point keeps the entire generic clock result and derives S5=13.",
  "The full6 endpoint binds literal iterPairs6 and iterPairs7, their widths, admissibility and all three carry zeros.",
  "Seven primitive private helper bodies are copied literally from the reviewed prior zero source.",
  "The eight new frame proofs use typed finite column balances with actual carries, not whole-word enumeration.",
  "All full5/5/6 imported audit types are literal and complete.",
  "The saved cut7/8 prefix analysis remains diagnostic necessary overapproximation and is not used by this Lean proof.",
  "This author review makes no independent, native, actual196 occurrence or unconditional P196 claim."
 ];
 return{schema:"p196-eight-prefix-back-zero-author-review-v1",status:"PASS_SOURCE_DATA_AUTHOR_ONLY_NATIVE_PENDING",role:"author",checks:rows.length,findings:findings.length,source:input.files.source.pin,audit:input.files.audit.pin,rows,frame_findings:frameFindings,terminal_cases:terminalCases,findings_detail:findings,native_stages:0,provider_original_acquisitions:0,ref_mutations:0};
}
