function checkPacket(I,H){
 const checks=[];function ck(name,condition,detail){checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [key,f]of Object.entries(I.files)){
   const actual=H(f.content),expected=I.origin_bindings[key].complete_body_pin;
   ck("complete_body_pin:"+key,same(actual,expected));
   ck("actual_leaf_binding:"+key,actual.git_blob===f.binding.entry.sha&&actual.bytes===f.binding.entry.size);
   const m=I.metadata["commits/"+f.binding.commit],chain=f.binding.parents;
   ck("actual_path_chain:"+key,!!m&&chain.length===f.binding.path.split("/").length&&chain[0].tree===m.tree.sha&&chain.every((p,n)=>p.entry.path===f.binding.path.split("/")[n]&&(n+1===chain.length||p.entry.sha===chain[n+1].tree))&&chain[chain.length-1].entry.sha===actual.git_blob);
 }
 for(const p of I.providers){
   const source=I.files[p.source_key].content,audit=I.files[p.audit_key].content;
   ck("provider_source_pin:"+p.id,same(H(source),{bytes:p.source.bytes,sha256:p.source.sha256,git_blob:p.source.git_blob}));
   ck("provider_audit_pin:"+p.id,same(H(audit),{bytes:p.audit.bytes,sha256:p.audit.sha256,git_blob:p.audit.git_blob}));
   const marker="theorem "+p.short_name,from=source.indexOf(marker)+marker.length,raw=source.slice(from,source.indexOf(":=",from));
   ck("provider_literal_type:"+p.id,raw===p.raw_type);
   const ai=audit.indexOf(p.endpoint),ei=audit.lastIndexOf("\nexample",ai)+1,afrom=ei+7;
   ck("provider_literal_expanded_audit:"+p.id,audit.slice(afrom,audit.indexOf(":=",afrom))===raw);
   const caller=audit.slice(ai+p.endpoint.length).trimStart().split("\n")[0].trim().split(/\s+/);
   ck("provider_nine_callers:"+p.id,same(caller,p.callers)&&caller.length===9);
   const nativeType=p.native_full_type_record.raw_public_types[p.endpoint];
   ck("accepted_native_literal_type:"+p.id,nativeType===raw);
   const receipt=JSON.parse(I.files[p.acceptance_record_key].content),accepted=(receipt.original_full_receipts||receipt.accepted).find(x=>x.module===p.module);
   ck("saved_acceptance_exact_row:"+p.id,same(accepted,p.original_acceptance)&&accepted.status==="STANDALONE_ACCEPTED_MODULE");
   ck("accepted_source_identity:"+p.id,accepted.source_sha256===H(source).sha256&&accepted.source_bytes===H(source).bytes&&accepted.source_commit===p.acceptance_identity.head);
   ck("original_stage_triple:"+p.id,accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS")&&accepted.stage_receipts.map(x=>x.name.split("-").slice(1).join("-")).join(",")==="compile,replay,audit");
   ck("standard_axioms:"+p.id,same([...accepted.observed_axioms[p.endpoint]].sort(),["Classical.choice","Quot.sound","propext"].sort()));
   ck("literal_null_keys_and_saved_object:"+p.id,accepted.trace===null&&accepted.canonical_replay_key===null&&accepted.object.bytes>0&&/^[a-f0-9]{64}$/.test(accepted.object.sha256));
   ck("saved_receipt_success:"+p.id,receipt.checks_failed===0&&receipt.accepted.some(x=>x.module===p.module));
 }
 const c=I.current;
 ck("one_new_public_endpoint",(c.source.match(/^theorem /gm)||[]).length===1);
 ck("four_accepted_imports",same(c.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),I.providers.map(x=>x.module)));
 ck("no_new_private_classifier",!/^private (?:def|theorem|lemma)/m.test(c.source)&&!c.source.includes("NgCell"));
 ck("all_direct_public_calls",I.providers.every(p=>c.proof.includes(p.module.split(".").pop()+"."+p.short_name)));
 ck("all_original_nine_inputs",c.raw_type.startsWith("\n    (k W a : Nat) (d : Nat → Nat)\n    (ha : a ≤ 1)")&&c.audit.includes("k W a d ha hcanon h0 h1 h2"));
 ck("full_original_type_preserved",c.raw_type.replace(I.assembly.addition,"")===I.assembly.selected_original_raw);
 ck("full_new_expanded_audit",c.audit.includes("example"+c.raw_type+":= by"));
 ck("source_literal_new_type",c.source.includes("theorem "+c.name+c.raw_type+":= by"));
 ck("strict_importer_context",["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false"].every(x=>c.source.includes(x)&&c.audit.includes(x)));
 ck("source_axiom_print",c.source.includes("#print axioms "+c.endpoint));
 ck("audit_axiom_print",c.audit.includes("#print axioms "+c.endpoint));
 ck("same_second_predecessor_calls",(c.proof.match(/\(k-2\) M s /g)||[]).length===3);
 ck("three_retained_bit_corners",c.raw_type.includes("((u = 0 ∧ e = 0) ∨ (u = 0 ∧ e = 1) ∨ (u = 1 ∧ e = 0))"));
 ck("late_clock_only_in_conclusion",c.raw_type.includes("(u = 1 → 10 ≤ k →")&&!c.raw_type.slice(0,c.raw_type.indexOf(") :\n")).includes("10 ≤ k"));
 ck("fourteen_arm_width_eight",c.raw_type.includes("(u = 0 → e = 1 →\n            8 ≤ W ∧"));
 ck("all_four_earlier_clock_levels",[3,4,5,6].every(n=>c.raw_type.includes("orbit 196 (k-"+n+")")));
 ck("all_map_and_carry_fields_retained",["q9","r9","s9","q14","r14","s14","r8"].every(n=>c.raw_type.includes("nextColumns (columnSum "+n)));
 ck("clock_reassociation_only",(c.proof.match(/simpa only \[Nat.sub_sub, Nat.reduceAdd\] using hchain/g)||[]).length===3);
 ck("no_computational_proof",!/\b(?:decide|native_decide|run_tac|axiom|sorry|admit)\b/.test(c.proof));
 ck("finite_guard_remains_qualified",I.finite_guard_lookup.conclusion.includes("No exact accepted")&&I.finite_guard_lookup.actions.finite_orbit_evaluations===0);
 ck("not_an_obstruction_claim",!c.raw_type.includes(": False")&&I.providers.find(x=>x.id==="six_three_fourteen").raw_type.includes("∃ r s u v"));
 ck("actual_pair_metadata",I.pair_metadata.sha===I.configuration.source_pair&&I.pair_metadata.parents.length===1&&I.pair_metadata.parents[0].sha===I.configuration.parent);
 ck("exact_two_source_additions",I.pair_delta.length===2&&I.pair_delta.every(x=>x.status==="added"&&x.path.startsWith(I.configuration.prefix+"/sources/")));
 ck("actual_pair_source_pins",I.pair_delta.some(x=>x.after.sha===H(c.source).git_blob)&&I.pair_delta.some(x=>x.after.sha===H(c.audit).git_blob));
 ck("native_remains_pending",I.configuration.source_status==="SOURCE_ONLY_NATIVE_PENDING"&&I.configuration.independent_review_status==="PENDING");
 ck("bounded_ownership_only",I.lookup_scope.global_absence_claim===false&&I.lookup_scope.new_classifier_reserved===false);
 ck("no_original_or_proof_actions",I.configuration.original_endpoint_requests===0&&I.authorship.supplier_proof_execution===0&&I.authorship.native_execution===0);
 return{schema:"p196-r126-accepted-three-lane-composition-static-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_UNCOMPILED":"FAIL",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,qualification:"Source/API/custody and explicit composition-frame checks only. No Lean parser, compiler, kernel replay, finite-orbit evaluation or accepted proof execution."};
}
