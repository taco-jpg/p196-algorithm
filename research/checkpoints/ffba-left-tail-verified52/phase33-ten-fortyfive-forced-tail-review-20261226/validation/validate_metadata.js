function validate(H,docs,input){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(n,c){checks.push({name:n,passed:!!c});if(!c)throw Object.assign(new Error(n),{checks});}
 for(const r of input.input_files){const t=docs[r.path];ck("present:"+r.path,typeof t==="string");ck("sha:"+r.path,H.sha256(t)===r.sha256);ck("blob:"+r.path,H.gitBlobOfText(t,H.utf8)===r.git_blob);ck("size:"+r.path,H.utf8(t).length===r.utf8_bytes);}
 const s=docs[input.source_path],old=docs["history/source_9fdf.lean"],mid=docs["history/source_da4f.lean"],p=H.inspectLeanSource(s),o=H.inspectLeanSource(old),m=H.inspectLeanSource(mid);
 ck("subject77_sha",H.sha256(s)==="77f04cd63d2ba95ca5db0c4f6aea788db92dc0582ca8983b63034e7c1ed718d0");ck("subject77_size",H.utf8(s).length===10036);ck("subject77_blob",H.gitBlobOfText(s,H.utf8)===input.subject.git_blob);
 const a="open N76UniformCapAccounting\n",l="open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n";
 ck("one_accounting_open",s.split(a).length===2);ck("one_literal_open",s.split(l).length===2);ck("first_inverse",mid.replace(a,"")===old);ck("second_inverse",s.replace(l,"")===mid);ck("whole_inverse",s.replace(a,"").replace(l,"")===old);
 ck("imports_unchanged",eq(p.imports,o.imports)&&eq(m.imports,o.imports));ck("audits_unchanged",eq(p.audits,o.audits)&&eq(m.audits,o.audits));ck("nine_headers",Object.keys(p.declarations).length===9);ck("three_audits",p.audits.length===3);
 for(const[n,d]of Object.entries(p.declarations)){ck("old_header:"+n,d.header===o.declarations[n]?.header);ck("mid_header:"+n,d.header===m.declarations[n]?.header);}
 ck("options_unchanged",eq(s.match(/^set_option .*$/gm),old.match(/^set_option .*$/gm)));ck("no_sorry_admit_axiom",!/\b(sorry|admit)\b/.test(s)&&!/^\s*(axiom|unsafe)\b/m.test(s));ck("no_bad_rw_simproc",!/\b(?:rw|rewrite)\s*\[[^\]]*\bNat\.reduce(?:Mod|Div|Add)\b/s.test(s));ck("no_by_contra",!/\bby_contra\b/.test(s));
 const dep=JSON.parse(docs["dependency_bindings.json"]),core=JSON.parse(docs["context/accepted553_core.json"]),map=new Map(core.pairs.map(r=>[r.module,r]));
 ck("exact553",H.sha256(docs["context/accepted553_core.json"])===dep.base_core_sha256&&core.accepted_count===553&&core.pairs.length===553);ck("six_accepted_snapshots",dep.accepted_api_snapshots.length===6);
 for(const r of dep.accepted_api_snapshots){const t=docs[r.path];ck("tuple:"+r.tuple.module,eq(map.get(r.tuple.module),r.tuple));ck("source:"+r.tuple.module,H.sha256(t)===r.source_sha256&&r.source_sha256===r.tuple.source_sha256);ck("git:"+r.tuple.module,H.gitBlobOfText(t,H.utf8)===r.git_blob);ck("imports:"+r.tuple.module,eq(H.inspectLeanSource(t).imports,r.tuple.imports));}
 ck("actual_direct_imports",eq(p.imports,[dep.heads_supplier.module,dep.complete_supplier.module]));ck("parent267",H.sha256(docs[dep.heads_supplier.path])==="26757c1e09856457563536e90e6564b9707079f30bd84e2156ca2131b3ef3885");ck("parent267_full_peer",H.sha256(docs["adopted_reviews/heads267_peer.json"])==="59f76cb75b3acd8609ac2345892cb4cbf9711c9e279de1660df664777d1fb5d0");
 const api=JSON.parse(docs["api_contracts.json"]);ck("six_api_headers",api.theorem_headers.length===6);ck("thirteen_api_definitions",api.definitions.length===13);
 for(const r of api.theorem_headers){ck("header:"+r.name,H.inspectLeanSource(docs[r.path]).declarations[r.name]?.header===r.header);ck("header_sha:"+r.name,H.sha256(r.header)===r.header_sha256);ck("header_source:"+r.name,H.sha256(docs[r.path])===r.source_sha256);}
 for(const r of api.definitions){ck("definition:"+r.name,docs[r.path].includes(r.text));ck("definition_sha:"+r.name,H.sha256(r.text)===r.sha256);ck("definition_source:"+r.name,H.sha256(docs[r.path])===r.source_sha256);}
 ck("bounded_namespace",docs["support/SevenFrameLiteralBridge.lean"].includes("namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge")&&docs["support/SevenFrameLiteralBridge.lean"].includes("def bounded"));
 ck("returning_namespace",docs["support/LeftPhase.lean"].includes("namespace N76UniformCapAccounting")&&docs["support/LeftPhase.lean"].includes("def ReturningLeftCap"));

 for(const[g,sha,logsha]of[["failed4f4e","a43fd0648dd669388b8654560129d93b4d12a18f4efcc6c754d309109e5be5c9","f7668ba5d4ecff5e57b1f5bbdd7d6b27528a5d984bffd23e865cea9e4c23497c"],["failed_e51","90d17be869c3bf1a436ac70ff3bc5838e090197320d3c49bbcc6225b15f037f7","fc0cf96c7f479d956ee62a94ab2f3d9bf106eee0749c3b9d098d86ad91bb7a7c"]]){
  const b="originals/"+g+"/",r=JSON.parse(docs[b+"receipt.json"]);ck("failed_receipt:"+g,H.sha256(docs[b+"receipt.json"])===sha);ck("failed_log:"+g,H.sha256(docs[b+"compile.log"])===logsha&&r.steps[0].log_sha256===logsha);ck("failed_source:"+g,H.sha256(docs[b+"source.lean"])===r.source_sha256);ck("failed_not_accepted:"+g,r.passed===false&&r.steps.length===1&&r.steps[0].exit_code===1&&!r.olean_sha256);
 }
 const comp=dep.complete_supplier,r=JSON.parse(docs["originals/complete/receipt.json"]),result=JSON.parse(docs["originals/complete/original_result.json"]),cs=docs[comp.path],cp=H.inspectLeanSource(cs);
 ck("complete_exact_source",H.sha256(cs)===comp.source_sha256&&cs===docs["originals/complete/source.lean"]);ck("complete_exact_receipt",H.sha256(docs["originals/complete/receipt.json"])===comp.receipt_sha256&&result.receipt_sha256===comp.receipt_sha256);
 ck("complete_original_pass",r.passed===true&&r.source_unchanged===true&&r.axiom_audit_passed===true);ck("complete_identity",r.module===comp.module&&result.module===comp.module&&r.source_sha256===comp.source_sha256&&result.source_sha256===comp.source_sha256);ck("complete_object_pin",r.olean_sha256===comp.object_sha256&&result.object_sha256===comp.object_sha256);ck("actual_context554",result.accepted_context.count===554);
 ck("no_accepted_rerun",result.accepted_context.accepted_compilations===0&&result.accepted_context.accepted_replays===0);ck("no_imported_audit_claim",result.separate_imported_audit_claimed===false);
 ck("original_steps",eq(r.steps.map(x=>x.name),["compile","official_kernel_replay"]));for(const x of r.steps){ck("original_exit:"+x.name,x.exit_code===0);ck("original_log:"+x.name,H.sha256(docs["originals/complete/"+(x.name==="compile"?"compile.log":"official_kernel_replay.log")])===x.log_sha256);}
 ck("six_original_audits",cp.audits.length===6&&eq(Object.keys(r.axioms).sort(),cp.audits.slice().sort())&&eq(r.axioms,result.axioms));const allowed=new Set(["propext","Classical.choice","Quot.sound"]);for(const[n,ax]of Object.entries(r.axioms))ck("axioms:"+n,ax.length>0&&new Set(ax).size===ax.length&&ax.every(x=>allowed.has(x)));
 ck("full_root_supplier_peer",H.sha256(docs["adopted_reviews/complete_root_peer.json"])==="a68cc861690fee88b3fad097c261514e65674b635d46bedb046d5ff891c03b43");
 const anchors={
  "scalar_bits":"(hr : r≤1) (hs : s≤1) (hu : u≤1) (hv : v≤1) (hw : w≤1)",
  "bounded_last":"(hx1 : 1≤x) (hx5 : x≤5) (hd18 : d≤18)",
  "A_reverse":"(hAr : (a+s)/10=1)","C_reverse":"(hCr : (c+v)/10=0)",
  "consumed_eight":"(he : 8=(d+1)%10+(4+(d+w)/10))",
  "terminal10":"(hm40 : phase40Prefix D=A++[10])","terminal4":"(hm42 : phase42Prefix B=C++[4])","terminal16":"(hm44 : phase44Prefix E=V++[16])",
  "aligned11":"(hm41 : B=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)","aligned00":"(hm43 : E=N152CarrySeparation.NeutralRunInverse.aligned C 0 0)",
  "whole_length":"have hh := congrArg List.length hmap","source_nil":"| nil => exact False.elim (hD rfl)","target_nil":"| nil => exact False.elim (hZ rfl)",
  "actual_tail":"exitCarry D.tail.reverse hi≤1",
  "phase40_tuple":"terminal_map_head D A 1 1 4 7 10","phase42_tuple":"terminal_map_head B C 0 0 2 5 4","phase44_tuple":"terminal_map_head E V 1 0 8 4 16",
  "same_Ar":"rw [actual_reverse_head A 1 hAne] at hAr","same_Cr":"rw [actual_reverse_head C 0 hCne] at hCr",
  "save_old":"have hkeep := hprior","save_next":"have hnextKeep := hnext.2.2.2",
  "select_actual_row":"simpa [TenFortyRows,hp.1] using hrows",
  "same_W_S":"Q 35=2::10::W ∧ Q 37=8::6::S","retain_old":"exact ⟨hkeep,hnextKeep,W,S",
  "complete_consumed_tail":"hm44,hm45,h45word,hU,hUne,hUr,h45r,h46word"};
 for(const[n,t]of Object.entries(anchors))ck("source_anchor:"+n,s.includes(t));
 ck("text_only",input.execution_context==="CLOUD_V8_TEXT_HASH_METADATA_ONLY"&&input.compiler_calls===0&&input.checker_calls===0&&input.object_reads===0);
 return{schema:"p196-forced77-independent-data-validation/v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,execution_context:input.execution_context,compiler_calls:0,checker_calls:0,proof_calls:0,object_reads:0};
}
