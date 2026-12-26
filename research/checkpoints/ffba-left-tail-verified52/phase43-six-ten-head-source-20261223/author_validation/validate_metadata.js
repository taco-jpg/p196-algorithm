function validateTenHead(input,H) {
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const s=input.source,p=input.pin,ins=H.inspectLeanSource(s),deps=input.dependencies;
 check("current source SHA",H.sha256(s)===p.sha256);
 check("current source Git",H.gitBlobOfText(s,H.utf8)===p.git_blob);
 check("current source bytes",H.utf8(s).length===p.bytes);
 check("source only status",p.status==="SOURCE_ONLY_NATIVE_PENDING"&&deps.own_native_status==="NOT_RUN");
 check("sole accepted604 import",ins.imports.length===1&&ins.imports[0]===deps.direct_import);
 check("six complete bodies",Object.keys(ins.declarations).length===6);
 check("three endpoint audits",ins.audits.length===3&&input.registry.length===3);
 check("no proof placeholders",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)\b/m.test(s));
 check("no rewrite simproc pattern",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(s));
 check("no unsupported by_contra",!s.includes("by_contra"));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("exact option "+opt,s.includes(opt));
 for(const [name,d] of Object.entries(input.headers))check("complete header "+name,ins.declarations[name]?.header===d.header);
 for(const row of input.registry){check("endpoint header "+row.theorem,ins.declarations[row.theorem]?.header===row.header);check("endpoint audit "+row.theorem,ins.audits.includes(row.theorem));}
 check("eight predicate literal preservation",input.preservation.literal_prefix&&input.preservation.new_conclusion.startsWith(input.preservation.old_conclusion+" ∧"));
 check("new literal hypothesis",s.includes("(hl10 : (Q 43).tail.tail.headD 0=10)"));
 for(const [module,row] of Object.entries(input.supports)){
  check("support SHA "+module,H.sha256(row.text)===row.sha256);
  check("support Git "+module,H.gitBlobOfText(row.text,H.utf8)===row.git_blob);
  check("support size "+module,H.utf8(row.text).length===row.bytes);
  if(row.accepted_tuple){check("accepted tuple source "+module,row.accepted_tuple.source_sha256===row.sha256);check("accepted tuple imports "+module,JSON.stringify(H.inspectLeanSource(row.text).imports)===JSON.stringify(row.accepted_tuple.imports));}
  check("original closure "+module,module===deps.direct_import||deps.transitive_import_names.includes(module));
 }
 check("twenty-one full sources",Object.keys(input.supports).length===21);
 for(const a of input.contracts){const row=input.supports[a.module];check("complete API "+a.module+"."+a.name,!!row&&row.text.includes(a.text));check("API SHA "+a.name,H.sha256(a.text)===a.sha256);check("API source identity "+a.name,!!row&&row.sha256===a.source_sha256&&row.git_blob===a.source_git_blob);}
 check("forty-six complete contracts",input.contracts.length===46);
 const rr=JSON.parse(input.original_result_text),rc=JSON.parse(input.original_receipt_text);
 check("exact original parent result",H.sha256(input.original_result_text)===deps.original_result_sha256);
 check("exact original parent receipt",H.sha256(input.original_receipt_text)===deps.original_receipt_sha256&&rr.receipt_sha256===deps.original_receipt_sha256);
 check("original parent source",rr.source_sha256===deps.direct_supplier.sha256&&rc.source_sha256===rr.source_sha256);
 check("original parent object metadata",rr.object_sha256===deps.direct_supplier.accepted_tuple.object_sha256&&rc.olean_sha256===rr.object_sha256);
 check("original receipt success",rc.passed===true&&rc.source_unchanged===true&&rc.axiom_audit_passed===true);
 check("original compile/checker",rc.steps.length===2&&rc.steps[0].name==="compile"&&rc.steps[1].name==="official_kernel_replay"&&rc.steps.every(x=>x.exit_code===0));
 check("four standard original audits",Object.keys(rc.axioms).length===4&&Object.values(rc.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 check("actual603 execution vs604 acceptance",rr.accepted_context.count===603&&deps.supplier_later_accepted_count===604);
 check("no parent accepted replay",rr.accepted_context.accepted_compilations===0&&rr.accepted_context.accepted_replays===0);
 check("249 original import names",deps.transitive_import_names.length===249);
 check("Root full raw-prefix peer",H.sha256(input.root_peer_text)===deps.parent_root_peer_sha256&&JSON.parse(input.root_peer_text).independence.independently_reviewed_raw_bodies===6);
 check("Cap independent additions peer",H.sha256(input.cap_peer_text)===deps.parent_cap_peer_sha256&&JSON.parse(input.cap_peer_text).independence.independently_reviewed_tail_additions.theorem_bodies===8);
 check("complete same-M terminal16",s.includes("(h44 : sixFollowingResidual M 1=W++[16])"));
 check("complete same-N phase46",s.includes("(h46 : Z=sixPhase46Residual N 1 0)"));
 check("actual high source outlet",s.includes("(hZr : exitCarry Z.reverse 1=1)"));
 check("actual aligned source",s.includes("(hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)"));
 check("complete target terminal4",s.includes("(hmap : sixPhase48Residual Y 6=T++[4])"));
 check("actual target reverse0",s.includes("(hTtwo : 2≤T.length) (hTr : exitCarry T.reverse 0=0)"));
 check("source reverse rewriting precedes head rewriting",s.includes("simp only [sixFollowingResidual,hMr] at hh")&&s.includes("simp only [sixPhase46Residual,hNr] at hhZ"));
 check("neutral small scalar context",s.includes("private theorem ten_high_scalar")&&s.includes("(hout : (z+k)/10=1) : z=13"));
 check("actual high source13 lower target",s.includes("have ht : t=(7+r)+6+exitCarry Y.reverse 0"));
 check("empty source and target boundaries",(s.match(/\| nil =>/g)||[]).length===6);
 check("all reverse bounds use membership",!s.includes("simpa [bounded]"));
 check("same nested L witness",s.includes("have hLsame : L1=L := (List.cons.inj hKword).2.symm"));
 check("same nested c witness",s.includes("have hcsame : c1=c := hc1def.symm.trans hcdef.symm"));
 check("same nested W witness",s.includes("have hWsame : W1=W := (List.cons.inj (hUinner.symm.trans hUword)).2"));
 check("same physical Q47 tail",s.includes("have hAtail : (Q 47).tail=Z"));
 check("same physical target8 guard",s.includes("using h50.2.2.2.2.2.2 hhead8"));
 check("new physical paired conclusion",s.includes("exitCarry (Q 47).tail.reverse 1=0 ∧ (Q 49).headD 0=7"));
 check("no new acceptance or object read",deps.full_current_core_reconstructed===false&&deps.object_reads===0&&deps.accepted_replays===0);
 return {schema:"p196-k6-ten-head-author-validation/v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_AND_API_BINDINGS":"FAIL_SOURCE_METADATA",execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass).map(x=>x.name),native_calls:0,compiler_calls:0,object_reads:0,accepted_replays:0,numerical_census:false,theorem_correctness_inferred_from_checks:false};
}