const checks=[];
const check=(id,condition,detail=null)=>{checks.push({id,pass:Boolean(condition),detail});if(!condition)throw Error(id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
const c=INPUT.construction;
const rebuilt=c.prelude+c.headers.map((h,i)=>h+c.proofs[i]).join("\n")+c.suffix;
check("source_reconstruction_exact",rebuilt===INPUT.source);
check("single_foundation_import",eq([...INPUT.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
check("two_public_endpoints",eq([...INPUT.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),INPUT.metadata.endpoints.map(e=>e.name.split(".").pop())));
check("no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(INPUT.source));
check("source_only_status",INPUT.metadata.status==="SOURCE_ONLY_UNCOMPILED"&&INPUT.metadata.native_runs===0);
check("source_pin_exact",eq(pin(INPUT.source),INPUT.metadata.source));
check("audit_pin_exact",eq(pin(INPUT.audit),INPUT.metadata.audit));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 check("source_option_"+option,INPUT.source.includes("set_option "+option));
check("backCarry_scope_source",INPUT.source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
check("backCarry_scope_audit",INPUT.audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
const expectedAudit="import "+INPUT.metadata.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n\n"+
 INPUT.metadata.endpoints.map((e,i)=>c.headers[i].replace("theorem "+e.name.split(".").pop(),"example")+" := by\n  exact "+e.name+"\n    "+e.arguments.join(" ")+"\n").join("\n")+"\n"+
 INPUT.metadata.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\n";
check("entire_expanded_audit_exact",expectedAudit===INPUT.audit);
function binders(header){
 const first=header.indexOf("\n");let dep=0,start=-1,res=[];
 for(let i=first;i<header.length;i++){
  if(header[i]==="("){if(dep++===0)start=i;}
  else if(header[i]===")"&&--dep===0){res.push(...header.slice(start+1,i).split(":")[0].trim().split(/\s+/));}
  else if(header[i]===":"&&dep===0)break;
 }
 return res;
}
INPUT.metadata.endpoints.forEach((e,i)=>{
 check("full_header_"+i,INPUT.source.includes(e.full_type+" := by")&&e.full_type===c.headers[i]);
 check("complete_arguments_"+i,eq(binders(e.full_type),e.arguments));
 check("argument_count_"+i,e.arguments.length===e.argument_count);
});
check("full2_14_12_scope",eq(INPUT.metadata.endpoints.map(e=>e.argument_count),[14,12])&&INPUT.metadata.argument_count===26);
for(const [name,x] of Object.entries(INPUT.context))check("context_pin_"+name,eq(pin(x.text),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
const foundation=INPUT.context["P196/Foundations/LychrelDigitSums.lean"].text;
for(const name of ["column_equation","back_column_equation","next_column_overflow_interior","carry_bounded","backCarry_bounded","output_bounded"])
 check("public_foundation_API_"+name,new RegExp("^theorem "+name+"\\b","m").test(foundation));
const helper=s=>{const a=s.indexOf("private theorem nongrowing_pair");return s.slice(a,s.indexOf("\n\n",a));};
check("one_literal_private_helper",helper(INPUT.source)===helper(INPUT.context.shared_private_helper_origin.text));
check("no_pending_source_import",!INPUT.source.includes("import P196.Direct196Nongrowth.OlderBranchSixthEighteen"));
check("exact_actual_r_guard",INPUT.metadata.actual_application.r_guard===6);
check("exact_actual_HGF",eq(INPUT.prefix_input.H,[4,11,15,10,11])&&eq(INPUT.prefix_input.G,[9,3,12,2,4])&&eq(INPUT.prefix_input.F,[18,7,4,5,8]));
const branches=INPUT.context["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].text;
const start=branches.indexOf("def growthSources");const a=branches.indexOf("[",branches.indexOf(":=",start));let depth=0,b=a;
for(;b<branches.length;b++){if(branches[b]==="[")depth++;if(branches[b]==="]"&&--depth===0)break;}
const table=JSON.parse(branches.slice(a,b+1));
check("exact_accepted_growth_sources",eq(table,INPUT.prefix_input.growthSources)&&table.length===12);
check("growth_source_projections",table.every(row=>[2,11].includes(row[3])&&[9,18].includes(row[4])));
const twoRank=INPUT.context["P196/Direct196Nongrowth/ActualElevenTwoRankRefinedClock00111.lean"].text;
check("exact_r6_correlated_quadruple",twoRank.includes("([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11])"));
const older=INPUT.context["P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean"].text;
check("same_growing_J_original_history",older.includes("9 ≤ J ∧ C = J+1")&&older.includes("wordPrefix (columnSum j J) 5 ∈ ElevenOlderIncomingBranches.growthSources"));
check("full24_does_not_supply_sixth",older.includes("columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]")&&!older.includes("columnSum d L 5] ="));
check("bounded_old31_lookup",INPUT.bounded_lookup.length===31&&new Set(INPUT.bounded_lookup.map(x=>x.path)).size===31);
const r=new Function("INPUT",INPUT.prefix_program)(INPUT.prefix_input);
check("expected_candidate_count",r.candidates===1824);
check("expected_retained_count",r.matches===744);
check("prefix_clock_agreement",r.records.every(x=>x.jBack[0]===1&&x.hBack[0]===0&&x.gBack[0]===0));
check("H5_exact_range_in_relaxation",eq(r.H5,[9,10,11,12,13,14]));
check("G5_exact_range_in_relaxation",eq(r.G5,[0,1,2,3,4,5,6,7,8,9]));
check("J5_exact_range_in_relaxation",eq(r.J5,[0,1,2,3,4,5,9,10,11,12,13,14]));
check("actual_H_low_carries",r.records.every(x=>x.hLow[4]===1&&x.hLow[5]===1&&x.hLow[6]===1));
check("actual_H_back_five",r.records.every(x=>x.hBack[5]===1));
check("actual_G_low_carries",r.records.every(x=>x.gLow[4]===0&&x.gLow[5]===0&&x.gLow[6]===0));
check("actual_G_back_five",r.records.every(x=>x.gBack[5]===0));
check("actual_H_balance",r.records.every(x=>x.G[5]+19===2*x.H[5]+x.hBack[6]));
check("actual_G_balance",r.records.every(x=>x.F[5]===2*x.G[5]+x.gBack[6]));
check("conditional_F6",r.records.every(x=>x.F[5]!==6||(x.H[5]===11&&x.G[5]===3&&x.hBack[6]===0&&x.gBack[6]===0)));
check("conditional_F15",r.records.every(x=>x.F[5]!==15||(x.H[5]===13&&x.G[5]===7&&x.hBack[6]===0&&x.gBack[6]===1)));
check("J_matched_actual_ports",r.records.every(x=>x.jLow[5]===x.jBack[4]));
check("J9_low_zero",r.records.every(x=>x.J[4]!==9||x.jLow[5]===0));
check("J18_low_one",r.records.every(x=>x.J[4]!==18||x.jLow[5]===1));
const small=x=>x.J[5]<=5&&x.H[5]===x.J[5]+9&&x.jLow[6]===0&&x.jBack[5]===0;
const wrap=x=>x.J[4]===18&&x.J[5]===9&&x.H[5]===9&&x.jLow[6]===1&&x.jBack[5]===1&&x.jBack[6]===1;
const large=x=>x.J[4]===18&&10<=x.J[5]&&x.J[5]<=14&&x.H[5]===x.J[5]&&x.jLow[6]===1&&x.jBack[5]===1;
check("all_three_J_alternatives",r.records.every(x=>small(x)||wrap(x)||large(x)));
check("J_small_and_large_inner_bits_retained",[small,large].every(test=>[0,1].every(bit=>r.records.some(x=>test(x)&&x.jBack[6]===bit))));
check("J_nine_wrap_retained",r.records.some(wrap));
check("conditional_H11",r.records.every(x=>x.H[5]!==11||[2,11].includes(x.J[5])));
check("conditional_H13",r.records.every(x=>x.H[5]!==13||[4,13].includes(x.J[5])));
check("both_F_conditions_survive",r.conditional.every(x=>x.rows===40));
const fourth=[];
for(const j3 of [2,11])for(const j4 of [9,18])for(const c3 of [0,1])for(const b5 of [0,1]){
 const c4=Math.floor((j3+c3)/10),c5=Math.floor((j4+c4)/10);
 const b4=Math.floor((j4+b5)/10),b3=Math.floor((j3+b4)/10);
 const h4=(j4+c4)%10+(j3+b4)%10;
 fourth.push({j3,j4,c3,b5,c4,c5,b4,b3,h4});
}
check("all_four_J3_J4_cases_tested",fourth.length===16);
check("H4_eleven_forces_J_match",fourth.filter(x=>x.h4===11).every(x=>x.c5===x.b4&&x.c5===(x.j4===18?1:0)));
check("forbidden_J3_11_J4_9_not_assumed_away",fourth.filter(x=>x.j3===11&&x.j4===9).every(x=>x.h4!==11));
check("prior_six_fixed_models_unchanged",INPUT.prior_model_summary.not_regenerated&&INPUT.prior_model_summary.first_branch.length===6&&INPUT.prior_model_summary.first_branch.every(x=>x.H5===11&&x.G5===3&&x.F5===6));
const summary={...r};delete summary.records;
summary.predecessor_cases={small:r.records.filter(small).length,nine_wrap:r.records.filter(wrap).length,large:r.records.filter(large).length};
return {
 schema:"first-older-fork-sixth-column-author-report-v1",
 verdict:"PASS_AUTHOR_DATA_AND_SOURCE_BINDINGS_ONLY",
 source_status:"SOURCE_ONLY_UNCOMPILED",
 check_count:checks.length,checks,source:pin(INPUT.source),audit:pin(INPUT.audit),
 endpoints:INPUT.metadata.endpoints.map(e=>({name:e.name,arguments:e.argument_count})),
 necessary_prefix_assessment:summary,
 additional_fourth_column_check:fourth,
 mathematical_limits:[
 "The actual same-row Lean proof has not been compiled.",
 "The finite prefix assessment supplies no arbitrary-width exclusion.",
 "No current sixth-prefix assumption or F5 case is promoted into the full24 domain.",
 "The first OlderForks branch remains unresolved; all three J-sixth alternatives survive.",
 "No host, native, provider-original, controller, or ref action occurred."
 ],
 native_runs:0,provider_original_acquisitions:0,ref_mutations:0
};