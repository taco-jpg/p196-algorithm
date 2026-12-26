function checkTwoFourSeven(I,U,G) {
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 check("fixed_pair",I.source_pair==="d682f0ec4dc6b93aa1f4e954311b7363194cf15e");
 for(const [name,s,p] of [["source",I.source,I.source_pin],["audit",I.audit,I.audit_pin],["accepted_donor",I.donor.content,I.donor.pin],["accepted_global",I.accepted_global.source,I.accepted_global.source_pin]])check(name+"_pin",same(pin(s),p));
 const imports=I.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 check("exact_two_imports",JSON.stringify(imports)===JSON.stringify(I.api.imports));
 check("audit_import",I.audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.api.module);
 const B=I.api.bindings[0],head="theorem "+B.endpoint.split(".").pop()+"\n    ";
 const a=I.source.indexOf(head),b=I.source.indexOf(" := by",a);
 check("one_full_type",I.api.full_type_count===1&&I.api.bindings.length===1);
 check("complete_source_type",a>=0&&b>a&&I.source.slice(a+head.length,b)===B.type_raw.trimEnd());
 check("complete_audit_type",I.audit.includes("example\n    "+B.type_raw.trimEnd()+" :=\n  "+B.application+"\n"));
 check("thirteen_callers",B.explicit_callers.length===13&&B.application===B.endpoint+" k W b v d hk hc hW hb hv h0 h1 h2");
 check("type_pin",same(pin(B.type_raw),B.type_utf8_pin));
 for(const [n,s] of [["source",I.source],["audit",I.audit]]) {
  check(n+"_axiom_print",s.includes("#print axioms "+B.endpoint));
  check(n+"_explicit_binders",s.includes("set_option autoImplicit false"));
  check(n+"_sync_elaboration",s.includes("set_option Elab.async false"));
  const code=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
  check(n+"_no_proof_escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/).test(code));
 }
 check("eleven_reuses",I.reuse.length===11&&new Set(I.reuse.map(x=>x.name)).size===11);
 for(const R of I.reuse) {
  check("literal_reuse_"+R.name,I.source.includes(R.body+"\n")&&I.donor.content.includes(R.body+"\n"));
  check("reuse_origin_"+R.name,same(pin(R.body),R.body_pin)&&R.origin===I.donor.commit&&R.source_path===I.donor.path);
 }
 for(const n of ["ng_four_seven","ng_four_seven_third","growing_four_seven_second","growing_four_seven_third","nongrowing_profile","growing_profile"])check("new_"+n,I.source.includes("private theorem "+n+"\n"));
 check("one_same_predecessor",(I.source.match(/actual_predecessor k W d hk hc hW5/g)||[]).length===1);
 check("width_reflection",I.source.includes("have hs := columnSum_symmetric d W 1")&&I.source.includes("rw [hi,h1,h2] at hs"));
 check("same_actual_global_call",I.source.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) a L hprev hp0"));
 check("global_upper_tail",I.source.includes("have hbound := (htail.2.2.2 (by omega)).2"));
 check("actual_time",B.type_raw.includes("Canonical (orbit 196 (k-1)) a L"));
 check("whole_column_join",B.type_raw.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i"));
 check("ng_selector",B.type_raw.includes("carry (columnSum a L) L = 0 ∧ L = W ∧ b+v ≤ 1"));
 check("g_selector",B.type_raw.includes("b = 1 ∧ carry (columnSum a L) L = 1 ∧ L+1 = W"));
 check("both_g_constraints",B.type_raw.includes("h ≤ v+z ∧ h ≤ v+r"));
 check("saved_new_diagnostic",I.scalar_diagnostic.assignments===1220&&I.scalar_diagnostic.antecedents===30&&I.scalar_diagnostic.failures.length===0&&I.scalar_diagnostic.old_predicate_censuses_rerun===0);
 check("two_actual_readbacks",I.source_readbacks.length===2&&I.source_readbacks.every(x=>x.status==="fulfilled"&&x.value.readback===true));
 check("honest_status",I.api.status==="SOURCE_ONLY_NATIVE_PENDING"&&I.api.native_acceptance===false);
 const blockers=checks.filter(x=>!x.pass);
 return {schema:"p196-two-four-seven-author-source-review-v1",status:blockers.length?"BLOCKED":"STATIC_SOURCE_CHECKS_PASS_NATIVE_PENDING",source_pair:I.source_pair,checks,checks_passed:checks.length-blockers.length,checks_failed:blockers.length,blockers,full_type_count:1,explicit_callers:13,reused_helpers:11,scalar_diagnostic_reexecutions:0,native_executions:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
