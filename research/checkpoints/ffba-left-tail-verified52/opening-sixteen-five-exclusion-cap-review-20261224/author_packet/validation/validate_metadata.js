function validateOpeningFive(docs,H){
 const checks=[]; const check=(name,condition,details)=>{checks.push({name,pass:!!condition,...(details===undefined?{}:{details})});};
 const main=docs["RootEightOpeningSixteenFiveExclusion.lean"], dep=JSON.parse(docs["dependency_bindings.json"]), iface=JSON.parse(docs["interface.json"]), core=JSON.parse(docs["evidence/accepted509_core.json"]);
 const parsed=H.inspectLeanSource(main);
 check("current_source_sha256",H.sha256(main)==="d4fb8f6fb5cbc4bbc319aa27b1fe48dde78a4bf45721c47622f809d972bbf0fd");
 check("current_source_git_blob",H.gitBlobOfText(main,H.utf8)==="fd06ad6e3d30c875446fa17737a040f8e91bfbda");
 check("current_source_bytes",H.utf8(main).length===31549);
 check("exact_two_direct_imports",JSON.stringify(parsed.imports)===JSON.stringify(dep.imports)&&parsed.imports.length===2);
 check("two_public_audits",parsed.audits.length===2&&iface.endpoints.length===2);
 for(const ep of iface.endpoints)check("full_endpoint_header:"+ep.name,parsed.declarations[ep.name]?.header===ep.header);
 check("twelve_declarations",Object.keys(parsed.declarations).length===12);
 check("no_sorry_admit_axiom",!/\b(?:sorry|admit)\b|^\s*axiom\b/m.test(main));
 check("no_unsupported_by_contra",!/\bby_contra\b/.test(main));
 check("no_simp_procedure_in_rw",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(main));
 check("no_native_decide_or_query",!/\bnative_decide\b|\b#eval\b|\bIO\./.test(main));
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("same_option:"+line,main.includes(line));
 check("accepted509_core_exact",core.pairs.length===509&&H.sha256(docs["evidence/accepted509_core.json"])==="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730");
 for(const r of dep.exact_api_snapshots){
  const s=docs[r.path];check("snapshot_sha:"+r.path,typeof s==="string"&&H.sha256(s)===r.source_sha256);check("snapshot_git:"+r.path,H.gitBlobOfText(s,H.utf8)===r.git_blob_sha);check("snapshot_bytes:"+r.path,H.utf8(s).length===r.utf8_bytes);
  if(r.accepted_pair){const old=core.pairs.find(p=>p.module===r.module);check("accepted_pair_exact:"+r.module,JSON.stringify(old)===JSON.stringify(r.accepted_pair));check("accepted_source_exact:"+r.module,old?.source_sha256===H.sha256(s));}else check("pending_not_accepted:"+r.module,!core.pairs.some(p=>p.module===r.module));
 }
 check("thirteen_exact_api_snapshots",dep.exact_api_snapshots.length===13);
 check("six_accepted_snapshots",dep.exact_api_snapshots.filter(r=>r.accepted_pair).length===6);
 check("both_direct_dependencies_pending",dep.direct_imports.length===2&&dep.direct_imports.every(r=>r.status==="REVIEWED_SOURCE_NATIVE_PENDING"));
 for(const r of dep.adopted_direct_reviews){check("adopted_review_sha:"+r.module,H.sha256(docs[r.path])===r.source_sha256);check("adopted_review_blob:"+r.module,H.gitBlobOfText(docs[r.path],H.utf8)===r.git_blob_sha);}
 for(const api of iface.private_apis){const s=docs[api.path],p=H.inspectLeanSource(s);check("private_API_source:"+api.name,H.sha256(s)===api.source_sha256);check("private_API_header:"+api.name,p.declarations[api.name]?.header===api.header);}
 const old=docs["support/RootEightOpeningSixteenHighPhaseFourRows.lean"],op=H.inspectLeanSource(old),oldName=iface.preservation.old_endpoint,newName=iface.preservation.new_endpoint;
 const oldCore=op.declarations[oldName].header.replace("returning_phase10_twelve_one_sixteen_high_phase4_rows","returning_phase10_twelve_one_sixteen_high_without_five").replace(/\s*:=\s*$/,"");
 check("entire_old_public_result_prefix",parsed.declarations[newName].header.startsWith(oldCore+" ∧"));
 const tuple=s=>s.slice(s.lastIndexOf("  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,")).split("⟩")[0].split("⟨")[1].replace(/\s+/g,"").split(",");
 const ot=tuple(old),nt=tuple(main);check("constructor160_to161",ot.length===160&&nt.length===161);check("all160_constructor_entries_exact",ot.every((v,i)=>nt[i]===v));check("single_appended_same_word_refinement",nt[160]==="hhigh_refined");
 for(const t of ["(hfour : phase4Residual C 10=N++[10])","(htwo : phase2Residual E e=D++[16])","(hsix : phase6Residual L 9=H++[4])","(hNr : exitCarry N.tail.reverse 1=1)","(hDr : exitCarry D.tail.reverse 1=1)","(hDf : exitCarry D 0=1)","have hh' : W.length+1+1=1","phase2_six_tail_head_upper E T e hE he htwo","phase4_thirteen_tail_head W T M","let V := N152CarrySeparation.NeutralRunInverse.aligned M 0 1","have hraw6 : phase6Residual (12::V) 9=2::phase6Residual V 12","have hid : F=F7","(h7word.symm.trans hrow7)","hrows hf2 hdnot"])check("word_transport:"+t,main.includes(t));
 check("raw_full_word_endpoint",iface.endpoints.some(e=>e.name.endsWith(".five_opening_phase6_next_carry_zero")));
 check("physical_refinement_endpoint",iface.endpoints.some(e=>e.name.endsWith(".returning_phase10_twelve_one_sixteen_high_without_five")));
 check("no_frozen38_change",dep.frozen_completion38_changed===false);
 check("zero_execution_counters",dep.compiler_calls===0&&dep.checker_calls===0&&dep.numeric_queries===0);
 return {schema:"p196-opening-sixteen-five-exclusion-author-validation/v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_TEXT_AND_API_BINDINGS_NATIVE_PENDING":"FAIL_AUTHOR_TEXT_OR_API_BINDINGS",execution_context:"CLOUD_V8_TEXT_METADATA_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,native_calls:0,math_proof_claim:"Lean source complete; own and transitive native gates pending."};
}
