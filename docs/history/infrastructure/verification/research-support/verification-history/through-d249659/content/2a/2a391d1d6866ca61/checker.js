"use strict";
const H=new Function(input.hash_library)();
const P=new Function(input.lean_contract_parser)();
const names=new Function("return ("+input.binder_names_function+");")();
const checks=[];
function need(id,ok,detail){checks.push({id,passed:!!ok,...(ok?{}:{detail:detail===undefined?null:detail})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pin(id,s,p){need(id,eq(H.pin(s),p),{actual:H.pin(s),expected:p});}
function imps(s){return [...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);}
const S=Object.fromEntries(Object.entries(input.selected).map(([k,v])=>[k,v.content]));
for(const [k,v] of Object.entries(input.selected))pin("selected_pin:"+k,v.content,v.pin);
for(const r of input.references)pin("reference_pin:"+r.key,r.content,r.pin);
for(const r of input.parent_plans)pin("parent_plan_pin:"+r.label,r.content,r.pin);
const refs=Object.fromEntries(input.references.map(r=>[r.key,r.content]));
const base=JSON.parse(input.parent_plans.find(x=>x.label==="middle_selected").content);
const broad=JSON.parse(input.parent_plans.find(x=>x.label==="selected24").content);
const plan=JSON.parse(S.plan);
const expectedCounts={scalar:[46,68,69],physical:[39,42]};
for(const c of input.configs){
 const s=S[c.key],full=S[c.key+"Full"],imported=S[c.key+"Imported"];
 need("module_source_pin:"+c.key,eq(H.pin(s),c.source));
 need("module_full_pin:"+c.key,eq(H.pin(full),c.audit));
 need("module_imported_pin:"+c.key,eq(H.pin(imported),c.imported_audit));
 const actualNames=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 need("exact_public_names:"+c.key,eq(actualNames,c.theorems));
 const examples=P.examples(full);
 need("full_count:"+c.key,examples.length===c.theorems.length);
 for(let i=0;i<c.theorems.length;i++){
  const n=c.theorems[i],sig=P.signature(s,n),contract=c.contracts[i];
  need("literal_full_type:"+n,P.norm(sig)===P.norm(examples[i].slice(0,examples[i].indexOf(":= by"))));
  need("saved_contract:"+n,contract.full_type===sig&&eq(contract.binder_names,names(sig)));
  need("argument_count:"+n,names(sig).length===expectedCounts[c.key][i],names(sig).length);
  need("full_exact_application:"+n,full.includes("exact _root_."+c.ns+"."+n+" "+names(sig).join(" ")));
  need("source_axiom_print:"+n,s.includes("#print axioms "+n));
  need("full_axiom_print:"+n,full.includes("#print axioms "+c.ns+"."+n));
  need("imported_axiom_print:"+n,imported.includes("#print axioms "+c.ns+"."+n));
 }
 need("imported_only_scope:"+c.key,imported.trim().split("\n").filter(Boolean).length===c.theorems.length+1);
 need("forbidden_proof_commands_absent:"+c.key,!/\b(sorry|admit|native_decide|run_tac)\b|^axiom\s/m.test(s));
 need("no_definitions:"+c.key,!/^def\s/m.test(s));
 need("source_only_label:"+c.key,s.includes("SOURCE_ONLY_UNCOMPILED"));
 const row=plan.targets.find(t=>t.module===c.module);
 need("target_row:"+c.key,!!row&&eq(row.source,c.source)&&eq(row.audit,c.audit)&&eq(row.imported_audit,c.imported_audit)&&eq(row.imports,imps(s))&&row.status==="SOURCE_ONLY_UNCOMPILED");
}
need("physical_audit_opens",S.physicalFull.includes("open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection"));
need("no_high_flat_reproof",S.physical.split("four_flat_high_seventh_scalar").length===2&&!S.scalar.includes("theorem four_flat_high_seventh_scalar"));
need("pending_high_flat_literal",eq(plan.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"],broad.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"]));
need("pending_high_flat_source_pin",eq(H.pin(refs.highFlat),plan.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"].source));
need("pending_high_flat_full_pin",eq(H.pin(refs.highFull),plan.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"].audit));
need("pending_high_flat_imported_pin",eq(H.pin(refs.highImported),plan.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"].imported_audit));
need("high_flat_port_still_required",refs.highFlat.includes("(uPort : t≤14 → uf7=1)"));
need("high_flat_only_one_branch",S.physical.includes("(by intro _; exact one)")&&S.physical.includes("rcases ports with one | neutral"));
need("neutral_eighth_kept",S.scalar.includes("(uf7=0 ∧ u8=9 ∧ uf8=0)")&&S.physical.includes("thirteen neutral.2.1 neutral.1"));
need("official_private_alias",S.physical.includes("Lean.mkPrivateNameCore supplier name")&&S.physical.includes(String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.physical.includes(String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"));
need("actual_private_header",refs.ten.includes("namespace Direct196Overflow.BTenEighteenZeroNineReturn")&&refs.ten.includes("private theorem growing_emission\n"));
for(const n of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow"])need("existing_foundation_api:"+n,new RegExp("(?:theorem|def) "+n+"\\b").test(refs.foundation));
const widths={x:"J",w:"J",v:"J+1",u:"J+2",r3:"J+2",r2:"J+2",r1:"J+2"};
const ads={x:"ax",w:"aw",v:"av",u:"au",r3:"a3",r2:"a2",r1:"a1"};
const transitions=[...S.physical.matchAll(/\(folded_carry_transition ([a-z0-9]+) \(([^)]*)\) ([567]) \(by omega\) ([a-z0-9.]+)\)\.2/g)];
need("twenty_reflected_transitions",transitions.length===20,transitions.length);
for(const m of transitions)need("reflected_field:"+m[1]+":"+m[3],m[2]===widths[m[1]]&&m[4]===ads[m[1]]+".2.2.2.1");
const bits=[...S.physical.matchAll(/carry_bounded ([a-z0-9]+) \(([^)]*)\) ([a-z0-9.]+)/g)];
need("twenty_carry_bit_bounds",bits.length===20,bits.length);
for(let i=0;i<bits.length;i++){const m=bits[i];need("carry_bit_field:"+i,m[2]===widths[m[1]]&&m[3]===ads[m[1]]+".2.2.1");}
const growing=[...S.physical.matchAll(/:= xTwoSeventhGrowingEmission ([wv]) \(([^)]*)\) ([567]) ([a-z]+) \(by decide\) \(by omega\) ([a-z]+)/g)];
need("six_growing_emissions",growing.length===6,growing.length);
for(const m of growing)need("growing_own_width:"+m[1]+":"+m[3],m[2]===widths[m[1]]&&m[4]===ads[m[1]]&&m[5]==="g"+m[1]);
const flat=[...S.physical.matchAll(/:= folded_emission_no_overflow ([a-z0-9]+) \(([^)]*)\) ([4567]) \(by omega\) ([a-z0-9.]+) ([a-z0-9]+)/g)];
need("nineteen_nongrowing_emissions",flat.length===19,flat.length);
const zeros={x:"zx",u:"zu",r3:"z3",r2:"z2",r1:"z1"};
for(const m of flat)need("flat_own_width:"+m[1]+":"+m[3],m[2]===widths[m[1]]&&m[4]===ads[m[1]]+".2.2.2.1"&&m[5]===zeros[m[1]]);
for(const r of ["r3","r2","r1"]){
 need("eighth_low_recurrence:"+r,S.physical.includes("have "+r+"Low7 : carry "+r+" 7="));
 need("eighth_forward_emission:"+r,S.physical.includes("show J+2-1-7=J+2-8 by omega,"+r+"Low7"));
}
const flatSig=P.signature(S.scalar,"four_flat_twelve_eighth_scalar");
need("full_seventh_carry_scalar",flatSig.includes("(r1t+(r1s+r1f/10)/10)%10+(r1t+h)%10"));
need("full_eighth_carry_scalar",flatSig.includes("(r1v+(r1t+(r1s+r1f/10)/10)/10)%10+(r1v+l)%10"));
need("same_flat_contract_prefix",P.norm(flatSig.slice(0,flatSig.indexOf("(twelve :")))===P.norm(P.signature(S.scalar,"four_flat_thirteen_neutral_nine_scalar").split("(thirteen :")[0]));
const raw=P.signature(S.physical,"seven_physical_steps_x_fifteen_two_seventh");
const wrap=P.signature(S.physical,"selected_ports_x_fifteen_two_seventh_impossible");
need("room_eight_retained",raw.includes("(room : 8≤J)")&&wrap.includes("(room : 8≤J)"));
need("exact_x_head",raw.includes("[4,9,15,5,11,15,2]"));
need("exact_eighth_choices",raw.includes("(xEighth : x 7=2 ∨ x 7=11 ∨ x 7=12)"));
for(const q of ["(selectedPort : d 4=13 → d 5=5 ∨ d 5=14)","(seventhPort : d 4=13 → d 5=14 → d 6=4 ∨ d 6=13 ∨ d 6=18)","(eighthPort : d 4=13 → d 5=14 → d 6=13 → d 7=5 ∨ d 7=14)"])need("visible_selected_condition:"+q,wrap.includes(q)&&!raw.includes(q));
need("eighth_supplier_projection",refs.eighthContext.includes("(d 6=13 → d 7=5 ∨ d 7=14)")&&!imps(S.physical).includes("P196.Direct196Overflow.SelectedFourteenEighthPortPhysical"));
need("new_two_modules_only",plan.targets.length===2&&Object.keys(plan.pending_providers).length===1);
need("literal124_count",Object.keys(plan.providers).length===124);
for(const [m,r]of Object.entries(plan.providers)){
 need("literal_provider:"+m,eq(r,base.providers[m]));
 need("literal_provider_imports:"+m,eq(plan.graph[m],base.graph[m])&&eq(plan.graph[m],r.imports));
}
const nodes=new Set(Object.keys(plan.graph)),seen=new Set(),active=new Set(),top=[];
function visit(m){if(["Lean","Std"].includes(m))return;if(seen.has(m))return;if(!nodes.has(m)||active.has(m))throw Error("graph missing/cycle "+m);active.add(m);for(const d of plan.graph[m])visit(d);active.delete(m);seen.add(m);top.push(m);}
for(const t of plan.targets)visit(t.module);
need("acyclic_exact127_graph",seen.size===127&&nodes.size===127&&plan.node_count===127);
need("literal_topological_order",eq(top,plan.topological_order));
need("exact195_project_edges",Object.values(plan.graph).flat().filter(x=>!["Lean","Std"].includes(x)).length===195&&plan.project_import_edges===195);
for(const [m,c]of Object.entries(plan.minimal_target_closures)){
 const reach=new Set();function go(x){if(["Lean","Std"].includes(x)||reach.has(x))return;reach.add(x);for(const y of plan.graph[x])go(y);}go(m);
 need("minimal_closure:"+m,c.node_count===reach.size&&eq(c.modules,top.filter(x=>reach.has(x))));
}
need("no_eighth_parent_import",!nodes.has("P196.Direct196Overflow.SelectedFourteenEighthPortPhysical"));
need("no_execution_claim",plan.native_actions===0&&plan.accepted_provider_replays===0&&input.qualification.lean_native==="NOT_RUN");
const hist=input.draft_history;
pin("original_scalar_pin",hist.original_scalar.content,hist.original_scalar.pin);
pin("generated_physical_pin",hist.generated_physical.content,hist.generated_physical.pin);
const repaired=hist.generated_physical.content
 .replace("have r2Far7 := (folded_carry_transition r2 (J+2) 7 (by omega) a2.2.2.1).2","have r2Far7 := (folded_carry_transition r2 (J+2) 7 (by omega) a2.2.2.2.1).2")
 .replace("open Direct196Overflow.SelectedXTwoSeventhScalar","open _root_.Direct196Overflow.SelectedXTwoSeventhScalar")
 .replace("open Direct196Overflow.SelectedHighSeventhFlatScalar","open _root_.Direct196Overflow.SelectedHighSeventhFlatScalar");
need("author_generated_draft_exact_delta",repaired===S.physical);
pin("saved_diagnostic_code",input.saved_local_diagnostic.code,input.saved_local_diagnostic.code_pin);
pin("saved_diagnostic_result",input.saved_local_diagnostic.result,input.saved_local_diagnostic.result_pin);
const D=JSON.parse(input.saved_local_diagnostic.result);
need("exact384_saved_profiles",D.profiles.length===384);
const counts={},keys={},summaries={},neutralCount={count:0};
for(let index=0;index<D.profiles.length;index++){
 const p=D.profiles[index],rows=p.rows;
 let ok=rows.length===7;
 for(let z=0;z<rows.length;z++){
  const r=rows[z],q=r.q;ok&&=q.length===8&&r.far.length===9&&r.lo.length===9&&r.far[8]===r.z&&r.lo[0]===0&&r.far[0]===r.mode;
  for(let i=0;i<8;i++)ok&&=q[i]>=0&&q[i]<=18&&r.far[i]===Math.floor((q[i]+r.far[i+1])/10)&&r.lo[i+1]===Math.floor((q[i]+r.lo[i])/10);
  const out=q.map((v,i)=>r.mode===0?(v+r.lo[i])%10+(v+r.far[i+1])%10:i===0?v%10+1:(v+r.lo[i])%10+(q[i-1]+r.far[i])%10);
  ok&&=eq(out,r.out)&&eq(out,z===6?p.current:rows[z+1].q);
 }
 need("saved_original_equations:"+index,ok);
 need("saved_modes:"+index,eq(rows.map(r=>r.mode),[0,1,1,0,0,0,0]));
 const U=rows[3],d=p.current;
 const first=U.q[5]===11&&((U.q[6]===13&&(U.far[7]===1||(U.far[7]===0&&U.q[7]===9&&U.far[8]===0)))||(U.q[6]===12&&[8,16,17].includes(U.q[7])));
 need("new_first_scalar_on_saved_profile:"+index,first);
 const middle=U.q[6]!==12||(d[4]===13&&d[5]===14&&d[6]>=7&&d[6]<=15&&(d[6]!==13||d[7]===18));
 need("new_middle_scalar_on_saved_profile:"+index,middle);
 const neutral=U.q[6]===13&&U.far[7]===0;
 if(neutral)neutralCount.count++;
 need("new_neutral_scalar_on_saved_profile:"+index,!neutral||(U.q[7]===9&&U.far[8]===0&&d[4]===13&&d[5]===15));
 need("new_raw_physical_conclusion:"+index,d[4]===13&&(d[5]>=15||(d[5]===14&&d[6]>=7&&d[6]<=15&&(d[6]!==13||d[7]===18))));
 const s13=d[5]===5||d[5]===14,s14=d[5]!==14||[4,13,18].includes(d[6]),s8=d[5]!==14||d[6]!==13||[5,14].includes(d[7]);
 need("conditional_selected_contradiction:"+index,!(s13&&s14&&s8));
 counts[p.e]=(counts[p.e]||0)+1;
 (keys[p.e]??=new Set()).add(rows.map(r=>r.z).join(""));
 const ss=summaries[p.e]??={after_selected13:0,after_selected14:0,after_eighth:0};
 if(s13)ss.after_selected13++;if(s13&&s14)ss.after_selected14++;if(s13&&s14&&s8)ss.after_eighth++;
}
for(const e of [2,11,12]){
 need("saved128_boundary_profiles:"+e,counts[e]===128&&keys[e].size===128);
 const original=D.summary.find(x=>x.e===e);
 need("saved_summary:"+e,["after_selected13","after_selected14","after_eighth"].every(k=>original[k]===summaries[e][k]));
}
need("neutral_countercase_retained",neutralCount.count>0);
need("no_surviving_selected_profile",D.remaining.length===0&&Object.values(summaries).every(x=>x.after_eighth===0));
return {schema:"p196-x-fifteen-two-seventh-author-checks-v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_CHECKS_NATIVE_PENDING":"FAIL_SOURCE_CHECKS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,selected_profile_summary:summaries,neutral_profile_count:neutralCount.count,scope:"Author source/contract/graph checks plus verification of the already saved 384 direct coefficient profiles. No new inverse graph or accepted certificate evaluation.",native_actions:0,python_actions:0,provider_replays:0};