function validateSevenNext(docs,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const main=docs["RootEightOpeningSixteenSevenNextCarry.lean"],dep=JSON.parse(docs["dependency_bindings.json"]),iface=JSON.parse(docs["interface.json"]),core=JSON.parse(docs["evidence/accepted509_core.json"]),p=H.inspectLeanSource(main);
 ck("exact_source_sha256",H.sha256(main)==="e4a8b63920de42449ab9fd15dd2c616c019bd1f19baf8c0436b99c90cb4bc592");
 ck("exact_source_git_blob",H.gitBlobOfText(main,H.utf8)==="b86ae04b6a149ed63a76c1d58d60424a7d51b492");
 ck("exact_source_bytes",H.utf8(main).length===22950);
 ck("sole_direct_import",p.imports.length===1&&JSON.stringify(p.imports)===JSON.stringify(dep.imports));
 ck("two_audited_endpoints",p.audits.length===2&&iface.endpoints.length===2);
 ck("nine_declarations",Object.keys(p.declarations).length===9);
 for(const e of iface.endpoints)ck("full_header:"+e.name,p.declarations[e.name]?.header===e.header);
 ck("no_unproved_admissions",!/\b(?:sorry|admit)\b|^\s*axiom\b/m.test(main));
 ck("no_by_contra",!/\bby_contra\b/.test(main));
 ck("no_simp_procedure_in_rw",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(main));
 ck("no_native_query",!/\bnative_decide\b|\b#eval\b|\bIO\./.test(main));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck("same_option:"+option,main.includes(option));
 ck("exact509_core",core.pairs.length===509&&H.sha256(docs["evidence/accepted509_core.json"])==="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730");
 ck("twelve_API_snapshots",dep.exact_api_snapshots.length===12);
 ck("six_exact_accepted_API_snapshots",dep.exact_api_snapshots.filter(r=>r.accepted_pair).length===6);
 for(const r of dep.exact_api_snapshots){
  const s=docs[r.path];ck("snapshot_sha:"+r.path,H.sha256(s)===r.source_sha256);ck("snapshot_git:"+r.path,H.gitBlobOfText(s,H.utf8)===r.git_blob_sha);ck("snapshot_bytes:"+r.path,H.utf8(s).length===r.utf8_bytes);
  const a=core.pairs.find(a=>a.module===r.module);if(r.accepted_pair){ck("accepted_pair:"+r.module,JSON.stringify(a)===JSON.stringify(r.accepted_pair));ck("accepted_source:"+r.module,a?.source_sha256===H.sha256(s));}else ck("native_pending:"+r.module,!a);
 }
 for(const r of dep.adopted_reviews)ck("review_sha:"+r.module,H.sha256(docs[r.path])===r.source_sha256);
 for(const a of iface.private_apis){const s=docs[a.path];ck("private_API_source:"+a.name,H.sha256(s)===a.source_sha256);ck("private_API_header:"+a.name,H.inspectLeanSource(s).declarations[a.name]?.header===a.header);}
 ck("only_one_private_stable_cons_API",iface.private_apis.length===1);
 const old=docs["support/RootEightOpeningSixteenHighPhaseFourRows.lean"],oldp=H.inspectLeanSource(old);
 const oldCore=oldp.declarations[iface.preservation.old_endpoint].header.replace("returning_phase10_twelve_one_sixteen_high_phase4_rows","returning_phase10_twelve_one_sixteen_seven_next_carry").replace(/\s*:=\s*$/,"");
 ck("full_old_result_prefix",p.declarations[iface.preservation.new_endpoint].header.startsWith(oldCore+" ∧"));
 const tuple=s=>s.slice(s.lastIndexOf("  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,")).split("⟩")[0].split("⟨")[1].replace(/\s+/g,"").split(",");
 const ot=tuple(old),nt=tuple(main);ck("160_to161_constructor",ot.length===160&&nt.length===161);ck("all160_entries_exact",ot.every((x,i)=>nt[i]===x));ck("new_actual_F7_conditional",nt[160]==="hnext_carry");
 for(const t of ["(hc : C.headD 0=7 ∨ C.headD 0=16)","(hNr : exitCarry N.tail.reverse 1=0)","(hfour : phase4Residual C 10=N++[10])","(hsix : phase6Residual L 9=H++[4])","have hMne : M≠[]","phase4_seven_sixteen_head_lower W c hW hc716","12≤V.headD 0 ∧ V.headD 0≤18","phase6Residual (17::V) 9=7::phase6Residual V 17","have htarget : 10≤(O++[4]).headD 0","have hid : F=F7","(h7word.symm.trans hrow7)","simpa only [hDid] using hd11","(Q 9).tail.tail.tail.headD 0=11"])ck("same_word_transport:"+t,main.includes(t));
 ck("N5_module_not_imported",!p.imports.some(n=>n.endsWith("FiveExclusion")));
 ck("new_late_following_carry_not_imported",!p.imports.some(n=>n.endsWith("FollowingCarry")));
 ck("frozen38_unchanged",dep.frozen_completion38_changed===false);
 ck("zero_author_runtime",dep.compiler_calls===0&&dep.checker_calls===0&&dep.numeric_queries===0);
 return {schema:"p196-opening-sixteen-seven-next-author-validation/v1",status:checks.every(r=>r.pass)?"PASS_AUTHOR_TEXT_AND_API_BINDINGS_NATIVE_PENDING":"FAIL_AUTHOR_TEXT_OR_API_BINDINGS",execution_context:"CLOUD_V8_TEXT_METADATA_ONLY",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,native_calls:0,mathematical_status:"Source complete; independent review and native gate pending."};
}
