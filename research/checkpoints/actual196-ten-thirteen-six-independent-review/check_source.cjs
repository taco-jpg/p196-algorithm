function decl(s,name){const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),m=new RegExp("^(?:private )?(?:theorem|def) "+escaped+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return (n?rest.slice(0,n.index):rest).trim();}
function check(T,E,V,H){
const checks=[],q=(name,pass,detail)=>checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(T[k]);
const A=J("api"),B=J("binding"),D=J("dependencies"),P=J("provenance"),G=J("supplier_genuine"),R=J("receipt"),eps=A.endpoints,e=eps[0],n=e.split(".").at(-1),raw=T.source.split("theorem "+n)[1].split(":=")[0],aud=T.audit.split("\nexample")[1].split(":=")[0];
q("fourteen_whole_references",E.length===14&&Object.keys(T).length===14&&new Set(E.map(r=>r.id)).size===14);
for(const r of E){const p=H(T[r.id]);q("whole_input:"+r.id,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
q("one_public_endpoint",eps.length===1&&(T.source.match(/^theorem /gm)||[]).length===1&&(T.audit.match(/^example/gm)||[]).length===1);
q("literal_full_imported_type",raw===aud&&H(raw).bytes===196);
q("actual196_no_fourth_premise",raw.includes("Canonical (orbit 196 k) d W")&&raw.includes("(hW : 5 ≤ W)")&&raw.includes("(h2 : columnSum d W 2 = 6)")&&!raw.includes("columnSum d W 3")&&raw.trim().endsWith("False"));
for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const expected=field.startsWith("raw")?raw:raw.trim();q("api_map:"+field,eq(Object.keys(A[field]),eps)&&A[field][e]===expected);q("binding_map:"+field,eq(A[field],B[field]));}
q("eight_callers",eq(A.argument_order[e],["k","W","d","hcanon","hW","h0","h1","h2"])&&A.explicit_argument_counts[e]===8&&T.audit.includes("  exact "+e+"\n    k W d hcanon hW h0 h1 h2"));
q("numeric_imported_type",A.explicit_imported_types===1&&B.explicit_imported_types===1);
q("actual_source_origin",A.source_origin===V.source.sha&&A.audit_origin===V.source.sha&&B.source_origin===V.source.sha&&B.audit_origin===V.source.sha);
q("actual_source_tree",B.source_tree===V.source.tree.sha&&V.binding.parents.length===1&&V.binding.parents[0].sha===V.source.sha);
for(const k of ["source","audit"]){q("source_api_pin:"+k,["bytes","sha256","git_blob"].every(x=>A[k][x]===H(T[k])[x]));q("actual_binding_pin:"+k,eq(B[k],A[k]));}
q("no_holes_unjustified_axioms_or_external_proofs",!/\b(sorry|admit|native_decide|run_tac|unsafe|implemented_by|by_contra)\b|^\s*(axiom|constant|opaque)\s/m.test(T.source+"\n"+T.audit));
q("source_options",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
q("exact_three_imports",eq(T.source.match(/^import .*$/gm),D.imports)&&D.imports.length===3);
q("exact_supplier_import",D.imports[2]==="import P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction");
for(const kind of ["source","audit"])q("ordered_axiom_prints:"+kind,eq((T[kind].match(/^#print axioms .*$/gm)||[]).map(x=>x.slice(14)),eps));
q("eighteen_literal_helpers",P.literal_helper_donor.count===18&&P.literal_helper_donor.helpers.length===18);
for(const x of P.literal_helper_donor.helpers){const a=decl(T.source,x.name),b=decl(T.literal_donor,x.name);q("literal_helper:"+x.name,a===b&&["bytes","sha256","git_blob"].every(k=>H(a)[k]===x[k]));}
q("literal_pure_clock_helper",decl(T.source,"positive_pred_strict")===decl(T.clock_donor,"positive_pred_strict")&&eq(H(decl(T.source,"positive_pred_strict")),P.literal_clock_helper.declaration_pin));
q("twentyfour_declarations_five_new",(T.source.match(/^(?:private )?(?:theorem|def) /gm)||[]).length===24&&P.new_declarations.length===5);
for(const x of P.new_declarations)q("new_complete_declaration:"+x.name,["bytes","sha256","git_blob"].every(k=>H(decl(T.source,x.name))[k]===x[k]));
const scalar=decl(T.source,"ng_one_zero_output_le_four");
q("new_scalar_has_output_bound",scalar.includes("(hy : y ≤ 4)")&&scalar.includes("NgCell x 1 0 y a b")&&scalar.includes("x ≤ 1 ∧ a = 0"));
q("new_scalar_retains_both_output_carries",scalar.includes("rcases haCases with ha0 | ha1")&&scalar.includes("rw [ha1] at hl he")&&scalar.includes("apply False.elim"));
q("new_scalar_diagnostic",V.scalar.assignments===76&&V.scalar.eligible===4&&V.scalar.failures.length===0&&V.scalar.cases.every(c=>c.x<=1&&c.a===0));
q("wrap_not_dropped",V.scalar.wrap.x===9&&V.scalar.wrap.y===9&&V.scalar.wrap.eligible_small_output===false);
const specs=[
["incoming_ten_thirteen_six_profile","growing_ten_thirteen_impossible",["p 0 = 5","p 1 = 6","p 2 = 13","p 3 ≤ 9"],"[0,0,0,1]","[0,0,1,0]"],
["incoming_five_six_thirteen_bounded_profile","growing_five_six_high_third_impossible",["p 0 = 2","p 1 = 13","p 2 = 6","p 3 ≤ 4"],"[0,0,1,0]","[0,1,0,0]"],
["incoming_two_thirteen_six_bounded_profile","growing_two_thirteen_impossible",["p 0 = 1","p 1 = 6","p 2 = 13","p 3 ≤ 1"],"[0,0,0,1]","[0,0,1,0]"]
];
for(const[name,growing,prefix,low,high]of specs){const text=decl(T.source,name);q("profile_exact_columns:"+name,prefix.every(x=>text.includes(x)));q("profile_exact_carries:"+name,text.includes(low)&&text.includes(high));q("profile_exhaustive_growth:"+name,text.includes("by_cases hn : carry p L = 0")&&text.includes(growing)&&text.includes("carry_bounded p L"));q("profile_complete_construction:"+name,text.includes("refine ⟨hng,hp0,hp1,hp2,")&&text.includes("hl1,hl2,hl3")&&text.includes("hng,hh1,hh2,hh3"));}
const first=decl(T.source,specs[0][0]),second=decl(T.source,specs[1][0]),third=decl(T.source,specs[2][0]);
q("first_no_fourth_hypothesis",!first.split(":=")[0].includes("(h3"));
q("first_high_transition_bound",first.includes("high_transition p L 3")&&first.includes("carry p (L-3) = (p 3+carry p (L-4))/10")&&first.includes("rw [hh3] at hback3"));
q("second_fourth_zero_zero",second.includes("ng_cell p L 3 0 0 (nextColumns p L 3)")&&second.includes("have hp3bound : p 3 ≤ 4 := by omega"));
q("third_fourth_one_zero",third.includes("ng_one_zero_output_le_four _ _ _ _ h3")&&third.includes("ng_cell p L 3 1 0 (nextColumns p L 3)"));
const proof=decl(T.source,n);
q("three_actual_predecessors",(proof.match(/\n    actual_predecessor /g)||[]).length===3);
for(const [tag,clock,obj,prev]of [["P","k","d","p"],["Q","(k-1)","p","q"],["R","((k-1)-1)","q","r"]]){q("full_actual_join:"+tag,proof.includes("hjoin"+tag)&&proof.includes("hcan"+tag)&&proof.includes("hnext"+tag));q("same_width:"+tag,proof.includes("have h"+tag+"W : L"+tag+" = W")&&proof.includes("subst L"+tag));q("positive_strict_clock:"+tag,proof.includes("positive_pred_strict "+clock));}
q("same_fourth_P_to_Q",proof.includes("rw [hjoinQ 3 (by omega)]\n    exact hP3"));
q("same_fourth_Q_to_R",proof.includes("rw [hjoinR 3 (by omega)]\n    exact hQ3"));
const supplier=D.consumed_public_supplier,short=supplier.name.split(".").at(-1),supplierRaw=T.supplier_source.split("theorem "+short)[1].split(":=")[0];
q("exact_same_R_supplier",proof.includes(supplier.name+"\n      (((k-1)-1)-1) W r hcanR hW hR0 hR1 hR2"));
q("terminal_contradiction",proof.includes("(Nat.le_trans hbound hR3)")&&proof.includes("¬ (7 ≤ (1 : Nat))"));
q("current_supplier_source",supplier.source_origin==="fc0768763f6e6286855c2af11ca79b1e28ce167b"&&G.source_origin_commit===supplier.source_origin);
q("original_supplier_audit",supplier.audit_origin==="f29f68e27175b4a3fd823970faae2830ba448ec4"&&G.audit_origin_commit===supplier.audit_origin);
for(const[k,id]of[["source","supplier_source"],["audit","supplier_audit"]])q("supplier_complete_pin:"+k,["bytes","sha256","git_blob"].every(v=>supplier[k][v]===H(T[id])[v]));
q("current_supplier_genuine",supplier.genuine.ref==="e627a79eef16787d183b66ab2f08ca78662e1d1a"&&supplier.genuine.git_blob===H(T.supplier_genuine).git_blob&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.checks_failed===0);
for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const expected=field.startsWith("raw")?supplierRaw:supplierRaw.trim();q("supplier_actual_type:"+field,supplier[field][supplier.name]===expected&&G[field][supplier.name]===expected);}
q("supplier_eight_actual_callers",supplier.explicit_argument_counts[supplier.name]===8&&eq(supplier.argument_order[supplier.name],["k","W","d","hcanon","hW","h0","h1","h2"]));
q("direct_import_only_Task30",eq(D.direct_unaccepted_imports,["P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"])&&D.Task49_module_imported===false&&D.fourth17_module_imported===false);
q("helper_donor_current_review",J("donor_genuine").source_origin===P.literal_helper_donor.ref&&J("donor_genuine").checks_failed===0&&P.literal_helper_donor.genuine.git_blob===H(T.donor_genuine).git_blob);
q("source_only_publication",R.native_acceptance===false&&R.lean_executed===false&&R.independent_current_review==="PENDING");
q("route_participation_disclosed",P.root_preliminary_route_attributed===true&&P.limited_algebra_consultation.agent==="Native117"&&P.limited_algebra_consultation.source_review===false);
q("strict_current_report_schema",T.strict_contract.includes('STANDARD = "p196-independent-source-api-review-v1"'));
return{schema:"p196-root95-six-independent-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,old_suites_replayed:0};
}
module.exports={check};
