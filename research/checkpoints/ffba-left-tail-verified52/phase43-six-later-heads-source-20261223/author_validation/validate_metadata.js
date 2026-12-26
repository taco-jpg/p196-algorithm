function validateK6Later(input,H) {
 const checks=[];
 const check=(name,condition)=>{checks.push({name,pass:!!condition});};
 const pin=input.source_pin,s=input.source,ins=H.inspectLeanSource(s);
 check("current SHA",H.sha256(s)===pin.sha256);
 check("current Git blob",H.gitBlobOfText(s,H.utf8)===pin.git_blob);
 check("current bytes",H.utf8(s).length===pin.bytes);
 check("source status",pin.status==="SOURCE_ONLY_NATIVE_PENDING");
 check("sole direct import",JSON.stringify(ins.imports)===JSON.stringify(input.dependencies.direct_imports));
 check("four audits",ins.audits.length===4);
 check("fourteen theorem declarations",Object.keys(ins.declarations).length===14);
 check("no proof placeholders",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)\b/m.test(s));
 check("no known rewrite simproc pattern",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(s));
 check("no unsupported by_contra",!s.includes("by_contra"));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("exact option "+opt,s.includes(opt));
 for(const [name,d] of Object.entries(input.headers))check("complete header "+name,ins.declarations[name]?.header===d.header);
 for(const r of input.registry){check("registered full header "+r.theorem,ins.declarations[r.theorem]?.header===r.header);check("registered audit "+r.theorem,ins.audits.includes(r.theorem));}
 check("Cap partial draft SHA",H.sha256(input.draft.source_text)===input.draft.sha256);
 check("Cap partial draft bytes",H.utf8(input.draft.source_text).length===11234);
 check("complete unchanged draft prefix",s.startsWith(input.draft.source_text));
 check("authorship disclosure",input.draft_mapping.original_author==="/root/left_cap_formalization"&&input.draft_mapping.current_author==="/root/left_tail_research");
 check("independent raw review qualification",input.draft_mapping.peer_independence.includes("Root or Environment independently reads"));
 for(const d of input.draft_mapping.original_declarations)check("retained Cap header "+d.name,ins.declarations[d.name]?.header===d.header);
 for(const d of input.draft_mapping.added_declarations)check("new Tail declaration "+d,!!ins.declarations[d]);
 check("six predicate literal prefix",input.preservation.literal_prefix&&input.preservation.new_conclusion.startsWith(input.preservation.old_conclusion+" ∧"));
 const parentModule=input.dependencies.direct_imports[0];
 for(const [module,row] of Object.entries(input.supports)){
  check("support SHA "+module,H.sha256(row.text)===row.sha256);
  check("support Git "+module,H.gitBlobOfText(row.text,H.utf8)===row.git_blob);
  check("support bytes "+module,H.utf8(row.text).length===row.bytes);
  if(row.accepted_tuple){check("accepted source tuple "+module,row.accepted_tuple.source_sha256===row.sha256);check("accepted imports tuple "+module,JSON.stringify(H.inspectLeanSource(row.text).imports)===JSON.stringify(row.accepted_tuple.imports));}
  check("original parent closure membership "+module,module===parentModule||input.dependencies.transitive_import_names.includes(module));
 }
 check("twenty full support sources",Object.keys(input.supports).length===20);
 for(const a of input.contracts){const row=input.supports[a.module];check("API text "+a.module+"."+a.name,!!row&&row.text.includes(a.text));check("API SHA "+a.module+"."+a.name,H.sha256(a.text)===a.sha256);check("API source "+a.module+"."+a.name,!!row&&row.sha256===a.source_sha256&&row.git_blob===a.source_git_blob);}
 check("thirty-seven complete contracts",input.contracts.length===37);
 const macro=input.dependencies.private_macro;
 check("exact reverse macro source",input.supports[macro.module].text.includes(macro.text));
 check("exact private reverse target",input.supports[macro.target.module].text.includes(macro.target.text));
 check("actual macro target source SHA",input.supports[macro.target.module].sha256===macro.target.source_sha256);
 check("parent full peer SHA",H.sha256(input.parent_peer_text)==="a8b12d0d71cb11342ef5a45862d2202601d9bfbe09c448245e7e601448d63c94");
 const rr=JSON.parse(input.original_result_text),rc=JSON.parse(input.original_receipt_text);
 check("genuine original parent source",rr.source_sha256===input.supports[parentModule].sha256&&rc.source_sha256===rr.source_sha256);
 check("genuine original parent object metadata",rr.object_sha256==="b8966198c4eac4adeb65ef8889120a243f1b66956e626b60bffac6dd5c38e265"&&rc.olean_sha256===rr.object_sha256);
 check("original receipt SHA",H.sha256(input.original_receipt_text)===rr.receipt_sha256&&rr.receipt_sha256==="e89c4c1057df7bfc6d7a0861b4b4706348b31d729b3659b549157883b46f7297");
 check("original result SHA",H.sha256(input.original_result_text)===input.dependencies.direct_supplier.original_result_sha256);
 check("original receipt passed",rc.passed===true&&rc.source_unchanged===true&&rc.axiom_audit_passed===true);
 check("original compile and replay only",rc.steps.length===2&&rc.steps[0].name==="compile"&&rc.steps[1].name==="official_kernel_replay"&&rc.steps.every(x=>x.exit_code===0));
 check("three original standard audits",Object.keys(rc.axioms).length===3&&Object.values(rc.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 check("original context598 distinct from acceptance599",rr.accepted_context.count===598&&input.dependencies.direct_supplier.later_acceptance_count===599);
 check("no accepted replay",rr.accepted_context.accepted_compilations===0&&rr.accepted_context.accepted_replays===0);
 check("248 original import names",input.dependencies.transitive_import_names.length===248);
 check("actual c and q definitions",s.includes("c=exitCarry L.reverse 0")&&s.includes("q=exitCarry W.reverse 1"));
 check("actual r and k definitions",s.includes("SixLaterFiveRows c q (exitCarry (Q 47).tail.reverse 1)")&&s.includes("(exitCarry (Q 49).tail.reverse 0)"));
 check("complete phase46 word retained",s.includes("Z=sixPhase46Residual N c d")&&s.includes("Z.length=W.length+1")&&s.includes("2≤Z.length"));
 check("complete phase48 terminal4 retained",s.includes("sixPhase48Residual Y b=T++[4]"));
 check("phase48 actual low inlet0",s.includes("(digits Y 0++[2+exitCarry Y 0])"));
 check("target length excludes terminal confusion",s.includes("2≤T.length")&&s.includes("T.length=S.length"));
 check("low actual first head bound",s.includes("Z.headD 0≤12")&&s.includes("Y.headD 0≤6"));
 check("same target head bound",s.includes("have ht : t=y+2")&&s.includes("(t+exitCarry O.reverse 0)/10=0"));
 check("actual reverse contradiction",s.includes("hT0.symm.trans hT1"));
 check("four empty-word discharges in new raw/word lemmas",(s.slice(input.draft.source_text.length).match(/\| nil =>/g)||[]).length===4);
 check("all reverse bounds explicit",!s.includes("simpa [bounded]"));
 check("same Q47 tail transport",s.includes("have hAtail : (Q 47).tail=Z"));
 check("same L witness identification",s.includes("have hLsame : L1=L := (List.cons.inj hKword).2.symm"));
 check("prior supplier retained before destructuring",s.includes("have hFollowingSaved := hFollowing"));
 check("actual physical not-four appended",s.includes("SixLaterActualTrace Q ∧ (Q 49).headD 0≠4"));
 check("only source-status authority",input.dependencies.authority_disclosure.current_new_source_native_status==="NOT_RUN"&&input.dependencies.authority_disclosure.new_core_reconstruction===false&&input.dependencies.authority_disclosure.object_reads===0);
 return {schema:"p196-k6-later-heads-author-validation/v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_AND_API_BINDINGS":"FAIL_SOURCE_METADATA",execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass).map(x=>x.name),native_calls:0,compiler_calls:0,object_reads:0,accepted_proof_replays:0,mathematical_census:false,theorem_correctness_inferred_from_checks:false};
}