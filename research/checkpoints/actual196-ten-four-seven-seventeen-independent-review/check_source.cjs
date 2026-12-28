function decl(s,name){const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),m=new RegExp("^(?:private )?(?:theorem|def) "+escaped+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return (n?rest.slice(0,n.index):rest).trim();}
function check(T,E,V,H){
const checks=[],q=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(T.api),B=JSON.parse(T.binding),D=JSON.parse(T.dependencies),P=JSON.parse(T.provenance),G=JSON.parse(T.supplier_genuine),R=JSON.parse(T.receipt),S=JSON.parse(T.status);
q("all_fifteen_inputs_complete",E.length===15&&Object.keys(T).length===15&&new Set(E.map(x=>x.id)).size===15);
for(const r of E){const h=H(T[r.id]);q("whole_input_"+r.id,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);}
const eps=A.endpoints,raw={},aud={};q("two_public_endpoints",eps.length===2&&(T.source.match(/^theorem /gm)||[]).length===2&&(T.audit.match(/\nexample/g)||[]).length===2);
for(let i=0;i<eps.length;i++){const e=eps[i],sn=e.split(".").at(-1);raw[e]=T.source.split("theorem "+sn)[1].split(":=")[0];aud[e]=T.audit.split("\nexample")[i+1].split(":=")[0];q("literal_imported_type_"+sn,raw[e]===aud[e]&&eq(H(raw[e]),V.endpoint_raw_pins[e]));for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const want=k.startsWith("raw")?raw[e]:raw[e].trim();q("api_"+k+"_"+sn,A[k][e]===want);q("binding_"+k+"_"+sn,B[k][e]===want);}q("nine_callers_"+sn,A.explicit_argument_counts[e]===9&&eq(A.argument_order[e],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&T.audit.includes("  exact "+e+" k W d hcanon hW h0 h1 h2 h3\n"));}
q("entire_incoming_interface_retained",raw[eps[1]].startsWith(raw[eps[0]].trimEnd()+" ∧"));
q("source_and_audit_actual_authority",A.source_origin===V.source_origin&&A.audit_origin===V.audit_origin&&B.source_origin===V.source_origin&&B.audit_origin===V.audit_origin&&B.source_tree===V.source_tree);
for(const kind of ["source","audit"]){q("source_api_pin_"+kind,["bytes","sha256","git_blob"].every(k=>A[kind][k]===H(T[kind])[k]));q("binding_pin_"+kind,["bytes","sha256","git_blob"].every(k=>B[kind][k]===H(T[kind])[k]));}
q("no_holes_new_axioms_or_external_proofs",!/\b(sorry|admit|native_decide|run_tac|unsafe|implemented_by)\b|^\s*(axiom|constant|opaque)\s/m.test(T.source+"\n"+T.audit));
q("no_recorded_by_contra_in_candidate",!/\bby_contra\b/.test(T.source));
q("source_options",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
q("exact_source_imports",eq((T.source.match(/^import .*$/gm)||[]).map(x=>x.slice(7)),D.direct_imports));
for(const kind of ["source","audit"])q(kind+"_ordered_axiom_prints",eq((T[kind].match(/^#print axioms .*$/gm)||[]).map(x=>x.slice(14)),eps));
q("twenty_literal_current_helpers",P.literal_helpers.length===20);
for(const x of P.literal_helpers){const a=decl(T.source,x.name),b=decl(T.literal_donor,x.name);q("literal_"+x.name,a===b&&eq(H(a),x.pin));}
q("literal_positive_clock_helper",decl(T.source,"positive_pred_strict")===decl(T.clock_donor,"positive_pred_strict")&&eq(H(decl(T.source,"positive_pred_strict")),P.clock_helper.pin));
for(const x of [...P.new_private_declarations,...P.new_public_declarations])q("whole_new_declaration_"+x.name,eq(H(decl(T.source,x.name)),x.pin));
q("exact_new_declaration_inventory",P.new_private_declarations.length===6&&P.new_public_declarations.length===2&&(T.source.match(/^(?:private )?(?:def|theorem)\s/gm)||[]).length===29);
const force=decl(T.source,"ten_four_seven_seventeen_forces_nongrowing");
for(const [name,fragment] of Object.entries({exhaustive_growth_split:"by_cases hng : carry p L = 0",head9:"have hp0 : p 0 = 9 := by omega",low0:"have hl1 : carry p 1 = 0 := by omega",high1:"have hh1 : carry p (L-1) = 1 := by omega",second14:"have hp1 := growing_ten_four_second_scalar",third:"have hp2 := growing_ten_four_seven_third_scalar",fourth_mod:"have hleft := Nat.mod_lt (p 3+a)",reflected_bound:"have hright : (2+9*a+b)%10 ≤ 3",both_bit_values:"rcases haCases with ha0 | ha1"}))q("direct_growing_"+name,force.includes(fragment));
q("fixed_quotient_closed_goal_tactic_absent",force.includes("      rw [hp1,hl1]\n    have hback2")&&!force.includes("      rw [hp1,hl1]\n      omega"));
q("variable_quotient_still_discharged",force.includes("      rw [hp2,hl2]\n      omega"));
for(const n of ["ng_zero_one_seventeen","ng_one_one_nine"])q("new_scalar_explicit_bit_split_"+n,decl(T.source,n).includes("rcases haCases with rfl | rfl"));
const profiles=[
 ["incoming_ten_four_seven_seventeen_profile","[5,2,3,18]","[0,0,0,0,1]","[0,0,0,1,1]","ten_four_seven_seventeen_forces_nongrowing"],
 ["incoming_five_two_three_eighteen_profile","[2,11,1,9]","[0,0,1,0,0]","[0,1,0,0,0]","five_two_forces_nongrowing"],
 ["incoming_two_eleven_one_nine_profile","[1,5,10,14]","[0,0,0,1,1]","[0,0,1,1,0]","two_eleven_small_third_forces_nongrowing"]
];
for(const [name,prefix,low,high,ng]of profiles){const b=decl(T.source,name);q(name+"_exact_profile",b.includes(prefix)&&b.includes(low)&&b.includes(high));q(name+"_nongrowth_and_four_cells",b.includes("have hng := "+ng)&&(b.match(/\(ng_cell p L [0-3] /g)||[]).length===4);q(name+"_no_dropped_carry_field",b.includes("refine ⟨hng,?_,?_,?_⟩")&&b.includes("hh1,hh2,hh3,hh4"));}
const front=decl(T.source,eps[1].split(".").at(-1)),typ=raw[eps[1]];
for(const fragment of ["actual196_ten_four_seven_seventeen_incoming k W d hcanon hW h0 h1 h2 h3","actual_predecessor (k-1) W p hkP hcanP hW","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW","(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"])q("same_witness_call_"+fragment,front.includes(fragment));
q("three_equal_widths_and_one_older_growth",typ.includes("Canonical (orbit 196 (k-1)) p W")&&typ.includes("Canonical (orbit 196 ((k-1)-1)) q W")&&typ.includes("Canonical (orbit 196 (((k-1)-1)-1)) r W")&&typ.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)")&&(typ.match(/nextColumns/g)||[]).length===4);
q("all_strict_clocks_retained",(typ.match(/0 < /g)||[]).length===4&&typ.includes("((((k-1)-1)-1)-1) < (((k-1)-1)-1)"));
q("all_terminal_bits_and_complete_carries_retained",typ.includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1")&&typ.includes("[10,4+9*a,6+9*b,8+9*c]")&&typ.includes("[0,1,a,b,c]")&&typ.includes("[1,a,b,c,t]"));
q("width8_same_r_contradiction",front.includes("have hl := hlowR")&&front.includes("have hh := hhighR")&&front.includes("have hi : W-4 = 4 := by omega")&&typ.includes("9 ≤ W"));
q("width9_same_s_overlap",front.includes("have hi : (W-1)-4 = 4 := by omega")&&front.includes("exact hh4.symm.trans hl4")&&typ.includes("(W = 8 → c = 0) ∧ (W = 9 → t = c)"));
const dep=D.consumed[0],sraw=T.supplier_source.split("theorem "+dep.endpoint.split(".").at(-1))[1].split(":=")[0];
q("supplier_full_original_raw_interface",sraw===dep.raw_public_type&&sraw===dep.raw_expanded_type&&sraw===G.raw_public_types[dep.endpoint]&&sraw===G.raw_expanded_types[dep.endpoint]);
q("supplier_original_authority_retained",G.source_origin_commit===dep.source.commit&&G.audit_origin_commit===dep.audit.commit&&G.source.commit===dep.source.commit&&G.audit.commit===dep.audit.commit&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);
q("four_supplier_by_contra_sites_qualified",(T.supplier_source.match(/\bby_contra\b/g)||[]).length===4&&D.compatibility_obligations.by_contra_sites.length===4&&R.dependency_preflight==="BLOCKED_PENDING_TASK37_COMPATIBILITY_REPAIR");
q("unsplit_supplier_scalar_qualified",decl(T.supplier_source,"two_eleven_growing_second_scalar")===D.compatibility_obligations.unsplit_scalar.declaration&&D.compatibility_obligations.repair_in_this_packet===false);
q("supplier_call_bound_to_actual_r",front.includes("TenFourEightOneReturnFrontier.actual196_one_five_ten_fourteen_incoming\n      (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
q("candidate_and_supplier_native_pending",A.native_acceptance===false&&R.native_acceptance===false&&R.lean_executed===false&&D.consumed[0].native_acceptance===false);
q("strict_standard_contract_present",T.strict_contract.includes('STANDARD = "p196-independent-source-api-review-v1"')&&T.strict_contract.includes('"standard-endpoint-maps-trimmed"'));
const models=[];for(const [lo,hi,y,expected]of [[0,1,17,[18,1,1]],[1,1,9,[14,1,0]]]){const sols=[],bad=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b){sols.push([x,a,b]);if(!eq([x,a,b],expected))bad.push([x,a,b]);}models.push({lo,hi,y,assignments:76,satisfying:sols,counterexamples:bad});q("new_ng_scalar_"+lo+"_"+hi+"_"+y,eq(sols,[expected])&&bad.length===0);}
let count=0,max=0;const bad=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let residue=0;residue<10;residue++){count++;const out=residue+(2+9*a+b)%10;max=Math.max(max,out);if(out>12)bad.push({a,b,residue,out});}q("new_direct_growth_fourth_bound_diagnostic",count===40&&max===12&&bad.length===0);models.push({kind:"fourth_growing_output",assignments:count,max_output:max,counterexamples:bad});
return{checks,diagnostics:models,native_acceptance:false,lean_processes:0};
}
module.exports={check};
