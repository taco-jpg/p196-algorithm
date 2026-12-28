function decl(s,name){const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),m=new RegExp("^(?:private )?(?:theorem|def) "+escaped+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return (n?rest.slice(0,n.index):rest).trim();}
function check(T,E,V,H){
const checks=[],q=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(T[k]);
const A=J("api"),B=J("binding"),D=J("dependencies"),P=J("provenance"),F=J("construction"),R=J("receipt"),G=J("supplier_genuine"),eps=A.endpoints,e=eps[0],n=e.split(".").at(-1),raw=T.source.split("theorem "+n)[1].split(":=")[0],aud=T.audit.split("\nexample")[1].split(":=")[0];
q("eighteen_complete_references",E.length===18&&Object.keys(T).length===18&&new Set(E.map(r=>r.id)).size===18);
for(const r of E){const p=H(T[r.id]);q("whole_input:"+r.id,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
q("one_endpoint",eps.length===1&&(T.source.match(/^theorem /gm)||[]).length===1&&(T.audit.match(/^example/gm)||[]).length===1);
q("raw214_exact_imported",raw===aud&&H(raw).bytes===214);
q("actual_prefix_general_bound",raw.includes("Canonical (orbit 196 k) d W")&&raw.includes("(hW : 5 ≤ W)")&&raw.includes("(h2 : columnSum d W 2 = 15)")&&raw.trim().endsWith("17 ≤ columnSum d W 3")&&!raw.includes("(h3"));
for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const w=f.startsWith("raw")?raw:raw.trim();q("api_complete_map:"+f,eq(Object.keys(A[f]),eps)&&A[f][e]===w);q("binding_complete_map:"+f,eq(A[f],B[f]));}
q("eight_exact_callers",eq(A.argument_order[e],["k","W","d","hcanon","hW","h0","h1","h2"])&&A.explicit_argument_counts[e]===8&&T.audit.includes("  exact "+e+"\n    k W d hcanon hW h0 h1 h2"));
q("numeric_imported_types",A.explicit_imported_types===1&&B.explicit_imported_types===1);
q("actual_source_identity",A.source_origin===V.source.sha&&A.audit_origin===V.source.sha&&B.core_tree===V.source.tree.sha&&B.core_parent===V.source.parents[0].sha&&V.binding.parents.length===1&&V.binding.parents[0].sha===V.source.sha);
for(const k of ["source","audit"]){q("complete_source_pin:"+k,["bytes","sha256","git_blob"].every(x=>A[k][x]===H(T[k])[x]));q("binding_same_pin:"+k,eq(B[k],A[k]));}
q("source_no_holes_extra_axioms_or_external_proofs",!/\b(sorry|admit|by_contra|native_decide|run_tac|unsafe|implemented_by)\b|^\s*(axiom|constant|opaque)\s/m.test(T.source+"\n"+T.audit));
q("strict_source_options",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
q("exact_three_imports",eq(T.source.match(/^import .*$/gm),D.imports)&&D.imports.length===3);
for(const kind of ["source","audit"])q("exact_axiom_prints:"+kind,eq((T[kind].match(/^#print axioms .*$/gm)||[]).map(x=>x.slice(14)),eps));
q("twentyfour_literal_helpers",P.literal_helper_count===24&&P.literal_helper_groups.reduce((n,g)=>n+g.helpers.length,0)===24);
const donorIds=["supplier_source","template_source","clock_donor"];
P.literal_helper_groups.forEach((g,i)=>{q("helper_group_source_pin:"+i,["bytes","sha256","git_blob"].every(k=>H(T[donorIds[i]])[k]===g.source[k]));for(const h of g.helpers){const a=decl(T.source,h.name),b=decl(T[donorIds[i]],h.name);q("literal_helper:"+h.name,a===b&&["bytes","sha256","git_blob"].every(k=>H(a)[k]===h[k]));}});
q("only_four_new_declarations",P.new_declarations.length===4&&(T.source.match(/^(?:private )?(?:theorem|def) /gm)||[]).length===28&&P.new_scalar_theorems===0);
for(const d of P.new_declarations)q("whole_new_declaration:"+d.name,["bytes","sha256","git_blob"].every(k=>H(decl(T.source,d.name))[k]===d[k]));
const pairs=[...F.profile_pairs,F.public_pair];q("four_template_pairs_28frames",pairs.length===4&&pairs.reduce((n,p)=>n+p.frames.length,0)===28);
for(const p of pairs){
 q("complete_template_old:"+p.old_name,p.old===decl(T.template_source,p.old_name)&&eq(H(p.old),p.old_pin));q("complete_template_new:"+p.new_name,p.new===decl(T.source,p.new_name)&&eq(H(p.new),p.new_pin));
 let x=p.old;for(const[f,i]of p.frames.map((f,i)=>[f,i])){q("frame_forward_count:"+p.new_name+":"+i,x.split(f.old).length-1===1);x=x.replace(f.old,f.new);}q("forward_full_exact:"+p.new_name,x===p.new);
 for(let i=p.frames.length-1;i>=0;i--){const f=p.frames[i];q("frame_inverse_count:"+p.new_name+":"+i,x.split(f.new).length-1===1);x=x.replace(f.new,f.old);}q("inverse_full_exact:"+p.old_name,x===p.old);
}
const specs=[
["incoming_ten_thirteen_fifteen_small_profile","growing_ten_thirteen_impossible","first_small_fourth",["p 0 = 5","p 1 = 6","p 2 = 17","p 3 ≤ 17"],"3 1 1","[0,0,0,1]","[0,0,1,1]"],
["incoming_five_six_seventeen_small_profile","growing_five_six_high_third_impossible","second_small_fourth",["p 0 = 2","p 1 = 13","p 2 = 8","p 3 ≤ 8"],"3 0 0","[0,0,1,0]","[0,1,0,0]"],
["incoming_two_thirteen_eight_small_profile","growing_two_thirteen_impossible","third_small_fourth",["p 0 = 1","p 1 = 6","p 2 = 14","p 3 ≤ 3"],"3 1 0","[0,0,0,1]","[0,0,1,0]"]
];
for(const[name,gr,scalar,cols,cell,lo,hi]of specs){const b=decl(T.source,name);q("profile_exact_prefix:"+name,cols.every(x=>b.includes(x)));q("profile_exact_carry_lists:"+name,b.includes(lo)&&b.includes(hi));q("profile_exhaustive_growth:"+name,b.includes("by_cases hn : carry p L = 0")&&b.includes(gr));q("profile_fourth_scalar:"+name,b.includes("ng_cell p L "+cell+" (nextColumns p L 3)")&&b.includes(scalar+" _ _ _ _ h3 hcell3"));q("profile_four_cells:"+name,(b.match(/have hcell[0-3] := ng_cell/g)||[]).length===4);}
const proof=decl(T.source,n);q("small_case_is_proved_exhaustive",proof.includes("by_cases hlarge : 17 ≤ columnSum d W 3")&&proof.includes("have hsmall : columnSum d W 3 ≤ 16 := by omega"));
q("three_actual_predecessors",(proof.match(/\n    actual_predecessor /g)||[]).length===3);
for(const[width,tag,clock]of[["L","P","k"],["M","Q","(k-1)"],["N","R","((k-1)-1)"]]){q("canonical_full_join:"+tag,proof.includes("hcan"+tag)&&proof.includes("hnext"+tag)&&proof.includes("hjoin"+tag));q("same_width:"+tag,proof.includes("have h"+width+"W : "+width+" = W")&&proof.includes("subst "+width));q("strict_nested_clock:"+tag,proof.includes("positive_pred_strict "+clock));}
q("same_fourth_16",proof.includes("rw [hjoinP 3 hfit3]\n    exact hsmall"));
q("same_fourth_17",proof.includes("rw [hjoinQ 3 hfit3]\n    exact hp3"));
q("same_fourth_8",proof.includes("rw [hjoinR 3 hfit3]\n    exact hq3"));
const supplier=D.consumed_public_supplier,sn=supplier.name.split(".").at(-1),st=T.supplier_source.split("theorem "+sn)[1].split(":=")[0];
q("lower8_same_R",proof.includes(supplier.name+"\n      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2"));
q("lower8_upper3_contradiction",proof.includes("¬ (8 : Nat) ≤ 3")&&proof.includes("Nat.le_trans hbound hr3"));
q("current_supplier_source",supplier.source_origin==="b749926e864b8a74ee7ebccce945805059757622"&&G.source_origin_commit===supplier.source_origin);
q("original_supplier_audit",supplier.audit_origin==="52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f"&&G.audit_origin_commit===supplier.audit_origin);
q("current_genuine_supplier",supplier.genuine.ref==="fa1aa28e770e99b1176f5ffca500d101d3e3deb2"&&supplier.genuine.git_blob===H(T.supplier_genuine).git_blob&&G.checks_failed===0&&G.status==="SOURCE_API_PASS_NATIVE_PENDING");
for(const k of ["source","audit"])q("supplier_pin:"+k,["bytes","sha256","git_blob"].every(f=>supplier[k][f]===H(T["supplier_"+k])[f]));
for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){const expected=f.startsWith("raw")?st:st.trim();q("supplier_complete_type:"+f,supplier[f][supplier.name]===expected&&G[f][supplier.name]===expected);}
q("supplier_eight_callers",supplier.explicit_argument_counts[supplier.name]===8&&eq(supplier.argument_order[supplier.name],["k","W","d","hcanon","hW","h0","h1","h2"]));
const trans=D.transitive_supplier;q("transitive_source_current",trans.source_origin===supplier.source_origin&&["bytes","sha256","git_blob"].every(k=>trans.source[k]===H(T.transitive_source)[k]));
q("transitive_original_audit",trans.audit_origin==="7dbeb94dc9c88600beb1f6dedf73326c6eda8062"&&["bytes","sha256","git_blob"].every(k=>trans.audit[k]===H(T.transitive_audit)[k]));
q("transitive_current_genuine",trans.genuine.ref===supplier.genuine.ref&&trans.genuine.git_blob===H(T.transitive_genuine).git_blob&&J("transitive_genuine").checks_failed===0);
q("only_current_supplier_imported",D.stronger_seven_module_imported===false&&D.fourth17_module_imported===false&&D.general_six_module_imported===false&&eq(D.direct_unaccepted_imports,["P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"]));
q("root_route_and_template_attributed",P.root_preliminary_route_attributed===true&&P.construction_template.new_statement_is_distinct===true&&P.construction_template.old_source_modified===false);
q("no_old_scalar_suite_replay",P.old_suites_replayed===false&&P.new_source_diagnostics_executed===0);
q("native_pending",R.native_acceptance===false&&R.lean_executed===false);
q("standard_report_supported",T.strict_contract.includes('STANDARD = "p196-independent-source-api-review-v1"'));
return{schema:"p196-root95-third15-independent-source-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,old_suites_replayed:0,new_scalar_diagnostics:0};
}module.exports={check};
