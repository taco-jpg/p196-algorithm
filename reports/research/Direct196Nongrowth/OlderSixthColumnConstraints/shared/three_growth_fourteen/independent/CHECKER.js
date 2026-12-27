const checks=[];
const check=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
check("whole_packet_pin",equal(pin(INPUT.packet),{bytes:INPUT.packet_pin.bytes,sha256:INPUT.packet_pin.sha256,git_blob:INPUT.packet_pin.git_blob}));
const packet=JSON.parse(INPUT.packet);
const fs=Array.isArray(packet.files)?Object.fromEntries(packet.files.map(x=>[x.path,x])):packet.files;
const read=path=>fs[path].content;
check("complete10member_packet",Object.keys(fs).length===10);
for(const [path,f] of Object.entries(fs))check("member_pin_"+path,equal(pin(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
const source=read("SOURCE.lean.txt"),audit=read("ImportedAudit.lean.txt"),meta=JSON.parse(read("ENDPOINTS.json")),ci=JSON.parse(read("COMPLETE_INPUTS.json"));
check("source_full_pin",equal(pin(source),{bytes:INPUT.source_pin.bytes,sha256:INPUT.source_pin.sha256,git_blob:INPUT.source_pin.git_blob}));
check("audit_full_pin",equal(pin(audit),{bytes:INPUT.audit_pin.bytes,sha256:INPUT.audit_pin.sha256,git_blob:INPUT.audit_pin.git_blob}));
check("accepted_foundation_exact",equal(pin(ci.foundation),{bytes:INPUT.accepted_foundation_pin.bytes,sha256:INPUT.accepted_foundation_pin.sha256,git_blob:INPUT.accepted_foundation_pin.git_blob}));
check("complete_source_input",ci.source===source&&ci.audit===audit);
check("one_literal_import",equal([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
check("one_public_endpoint",equal([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["three_growth_fourteen_forces_six_or_fifteen"]));
check("one_private_emission_helper",equal([...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["growing_sixth_emission"]));
check("whole_public_type_independent_literal",source.includes(INPUT.expected_full_type+" := by"));
check("metadata_whole_type",meta.endpoints[0].full_type===INPUT.expected_full_type);
check("metadata17arguments",equal(meta.endpoints[0].arguments,INPUT.expected_arguments)&&equal(meta.public_argument_counts,[17]));
const qname="P196.Direct196Nongrowth.ThreeGrowthSixthFourteen.three_growth_fourteen_forces_six_or_fifteen";
const expectedAudit="import P196.Direct196Nongrowth.ThreeGrowthSixthFourteen\nopen DecimalDigits FoldedDecimal\nset_option autoImplicit false\nset_option Elab.async false\n\n"+
 INPUT.expected_full_type.replace("theorem three_growth_fourteen_forces_six_or_fifteen","example")+" := by\n  exact "+qname+"\n    "+INPUT.expected_arguments.join(" ")+"\n\n#print axioms "+qname+"\n";
check("entire_full17_audit_literal",audit===expectedAudit);
check("no_holes_axioms_or_unsafe",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(source));
check("standard_audit_query_source",source.includes("#print axioms three_growth_fourteen_forces_six_or_fifteen"));
check("standard_audit_query_imported",audit.includes("#print axioms "+qname));
check("same_actual_joins",INPUT.expected_full_type.includes("∀ i, i < N+1 → nextColumns f N i = a i")&&INPUT.expected_full_type.includes("∀ i, i < N+2 → nextColumns a (N+1) i = e i"));
check("all_three_actual_growth_clocks",["(hfG : carry f N = 1)","(haG : carry a (N+1) = 1)","(heG : carry e (N+2) = 1)"].every(x=>source.includes(x)));
check("actual_D5_expression",source.includes("(hD5 : nextColumns e (N+2) 5 = 14)"));
check("both_F4_alternatives",source.includes("(hF4 : f 4 = 8 ∨ f 4 = 17)"));
check("A4_E4_join_premises",source.includes("(hA4 : a 4 = 13) (hE4 : e 4 = 4)"));
check("no_selected_or_occurrence_premise",!/selected|Canonical|orbit 196/.test(INPUT.expected_full_type));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option_"+option,source.includes("set_option "+option));
for(const name of ["folded_emission_overflow","folded_delay_update","folded_carry_transition","carry_bounded"])
 check("public_Foundation_"+name,new RegExp("^theorem "+name+"\\b","m").test(ci.foundation));
check("Std_dependency",ci.foundation.startsWith("import Std\n"));
check("correct_growing_emission_API",ci.foundation.includes("nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)"));
check("correct_actual_delay_API",ci.foundation.includes("extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10"));
check("private_index_bridge_exact",source.includes("have hIndex : L-1-4 = L-5 := by omega")&&source.includes("rw [hIndex] at hDelay")&&source.includes("rw [hDelay] at hEmit"));
check("actual_reflected_A_recurrence",source.includes("(folded_carry_transition a (N+1) 5 (by omega) ha.2.2.2.1).2"));
check("actual_reflected_F_recurrence",source.includes("(folded_carry_transition f N 5 (by omega) hf.2.2.2.1).2"));
check("actual_sixth_bounds",["he.2.2.1 5","ha.2.2.1 5","hf.2.2.1 5"].every(x=>source.includes(x)));
check("actual_inner_carry_bounds",source.includes("carry a ((N+1)-1-5) ≤ 1")&&source.includes("carry f (N-1-5) ≤ 1"));
check("no_supplementary_table_in_proof",!source.includes("LOCAL_ARITHMETIC")&&!source.includes("prefix_exploration")&&!source.includes("native_decide"));
const supplied=JSON.parse(read("LOCAL_ARITHMETIC.json"));
const modDigit=(x,c)=>x+c-10*Math.floor((x+c)/10);
function step(prev,x,low4,back6){
 const low5=Math.floor((prev+low4)/10);
 const low6=Math.floor((x+low5)/10);
 const back5=Math.floor((x+back6)/10);
 const back4=Math.floor((prev+back5)/10);
 return {low5,low6,back5,back4,out:x+prev+low5+back5-10*(low6+back4)};
}
const expectedRows=[];let eCount=0,aCount=0;
for(let ev=0;ev<=18;ev++)for(const el of [0,1])for(const eb of [0,1]){
 const E=step(4,ev,el,eb);if(E.out!==14)continue;eCount++;
 for(let av=0;av<=18;av++)for(const al of [0,1])for(const ab of [0,1]){
  const A=step(13,av,al,ab);if(A.out!==ev)continue;aCount++;
  for(const fv4 of [8,17])for(let fv=0;fv<=18;fv++)for(const fl of [0,1])for(const fb of [0,1]){
   const F=step(fv4,fv,fl,fb);if(F.out!==av)continue;
   expectedRows.push({e5:ev,eLow4:el,eBack6:eb,eLow5:E.low5,eBack5:E.back5,d5:E.out,
    a5:av,aLow4:al,aBack6:ab,aLow5:A.low5,aBack5:A.back5,
    f4:fv4,f5:fv,fLow4:fl,fBack6:fb,fLow5:F.low5,fBack5:F.back5});
  }
 }
}
check("independent_linear_emission_128rows",expectedRows.length===128);
check("independent_E_A_counts",eCount===2&&aCount===16);
check("complete128_row_readback_and_order",equal(expectedRows,supplied.rows));
check("supplied_count_metadata",supplied.cases===128&&supplied.E_candidates===2&&supplied.A_candidates===16);
for(let i=0;i<supplied.rows.length;i++){
 const r=supplied.rows[i],E=step(4,r.e5,r.eLow4,r.eBack6),A=step(13,r.a5,r.aLow4,r.aBack6),F=step(r.f4,r.f5,r.fLow4,r.fBack6);
 check("actual_linear_row_"+i,E.out===14&&A.out===r.e5&&F.out===r.a5&&r.e5===9&&r.a5===14&&[6,15].includes(r.f5));
}
const eBranches=[];
for(let x=0;x<=18;x++)for(const b of [0,1]){
 if(modDigit(x,0)+modDigit(4,b)===14)eBranches.push({x,b});
}
check("E_step_without_extra_inner_premise",equal(eBranches,[{x:9,b:1}]));
const aBranches=[];
for(let x=0;x<=18;x++)for(const inner of [0,1]){
 const back=Math.floor((x+inner)/10);
 if(modDigit(x,1)+modDigit(13,back)===9)aBranches.push({x,inner,back});
}
check("A_step_exact_5_or14",equal([...new Set(aBranches.map(x=>x.x))],[5,14]));
check("F_delayed_digit_lower7",[8,17].every(prev=>[0,1].every(back=>modDigit(prev,back)>=7)));
check("lower7_removes_A5",[5,14].filter(x=>x>=7).length===1&&[5,14].filter(x=>x>=7)[0]===14);
const fBranches=[];
for(const prev of [8,17])for(let x=0;x<=18;x++)for(const low4 of [0,1])for(const inner of [0,1]){
 const S=step(prev,x,low4,inner);
 if(S.out===14)fBranches.push({prev,x,low4,inner});
}
check("final_F_cases_complete",equal([...new Set(fBranches.map(x=>x.x))].sort((a,b)=>a-b),[6,15]));
check("both_F_cases_retained",fBranches.some(x=>x.x===6)&&fBranches.some(x=>x.x===15));
check("separate_prefix_data_not_admission",packet.native===0&&meta.native===0&&supplied.native===0);
return {schema:"independent-three-growth-sixth-review-v1",verdict:"PASS_SOURCE_API_MATHEMATICS_ONLY",
 reviewer:INPUT.reviewed_by,source:INPUT.source_pin,audit:INPUT.audit_pin,packet:INPUT.packet_pin,
 checks:checks.length,results:checks,
 findings:[
 "The complete 17-argument type retains three SAME admissible functions, exact growing widths/clocks, both joins, and current nextColumns e 5=14.",
 "The full imported audit is independently reconstructed byte for byte; it does not hide a cut or add a premise.",
 "The private growing emission is exactly Foundation overflow emission plus the reflected delayed digit at index4; N>=6 supplies every index.",
 "E4=4 forces its low carry5=0; current coefficient14 forces E5=9 from the bounded actual reflected carry.",
 "A4=13 forces low carry5=1. Its actual reflected recurrence gives A5=5 or14.",
 "Both F4 alternatives provide a delayed digit at least7, so the SAME F->A edge excludes A5=5.",
 "The actual F reflected recurrence, not an independently chosen bit, gives F5=6 or15 after A5=14.",
 "All coefficients are bounded by their retained Admissible hypotheses and all used carries by the accepted Foundation bound.",
 "There is no assumed whole-word realization, occurrence in orbit196, selected-Q certificate, or center bypass.",
 "The independent arithmetic evaluation uses the linear column equation and reproduces all128 supplied rows and exact order.",
 "The supplied five-edge prefix exploration is separately pinned, not used as a Lean proof or arbitrary-width conclusion.",
 "Nat.reduceAdd is the Std numeral simplification invoked only on the constant4+1; the nonconstant subtraction identity is proved explicitly.",
 "The source and audit remain unchanged.",
 "No native, host, provider-original, controller, or ref action occurred."
 ],
 supplemental:{rows:expectedRows.length,E_candidates:eCount,A_candidates:aCount,method:"Independent linear column-emission evaluation, not author program execution"},
 source_native_status:"SOURCE_ONLY_UNCOMPILED",native:0,host:0,refs:0,provider_originals:0
};