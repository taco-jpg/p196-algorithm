function inspectH10KernelRepair(I,H) {
  const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ck(topic,name,pass){rows.push({topic,name,pass:!!pass});}
  const decls=s=>{const d=[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|instance)\s+([^\s(:]+)/gm)].map(m=>({name:m[1],start:m.index,kind:m[0]}));return d.map((x,i)=>{const end=d[i+1]?.start??s.length,body=s.slice(x.start,end),sep=body.indexOf(":=");return {...x,end,body,header:sep<0?body:body.slice(0,sep)};});};
  const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  for(const k of ["basis_source","successor_source","exact_delta","failure_receipt","saved_plan","sdk_init","sdk_elab","words_source","words_receipt","words_adoption","parent_source","parent_receipt","imported_audit"])ck("whole_text",k,typeof I[k]?.text==="string"&&eq(H(I[k].text),I[k].identity));
  const old=I.basis_source.text,cur=I.successor_source.text,D=JSON.parse(I.exact_delta.text),F=JSON.parse(I.failure_receipt.text),W=JSON.parse(I.words_receipt.text),WA=JSON.parse(I.words_adoption.text),P=JSON.parse(I.parent_receipt.text),plan=JSON.parse(I.saved_plan.text);
  ck("basis","exact_failed_source",I.basis_source.identity.git_blob==="4bc0ed5e9cd28ce8f1eda68126aa948730d789e1");
  ck("basis","fresh_successor",I.successor_source.identity.git_blob!==I.basis_source.identity.git_blob);
  ck("delta","identities",eq(D.basis,I.basis_source.identity)&&eq(D.successor,I.successor_source.identity));
  ck("delta","479_spans",D.span_count===479&&D.spans.length===479);
  const od=decls(old),nd=decls(cur),om=new Map(od.map(x=>[x.name,x])),nm=new Map(nd.map(x=>[x.name,x]));
  const selected=od.filter(d=>/^(h3_inverse_row_|h3_grandparent_row_|h10_parent_cover_)/.test(d.name)&&/^private theorem \w+ :\n[\s\S]*?:= by\n  decide\n/.test(d.body));
  const names=selected.map(x=>x.name),ns=new Set(names);
  ck("scope","exact_names",eq(D.spans.map(x=>x.declaration),names));
  ck("scope","binder_free_closed_headers",selected.every(d=>d.body.startsWith("private theorem "+d.name+" :\n")));
  ck("scope","38_39_402_partition",eq([names.filter(n=>n.startsWith("h3_inverse_row")).length,names.filter(n=>n.startsWith("h3_grandparent")).length,names.filter(n=>n.startsWith("h10_parent_cover")).length],[38,39,402]));
  let forward=old,reverse=cur,offset=0;
  for(let i=0;i<D.spans.length;i++){
    const d=D.spans[i],decl=om.get(d.declaration),expected=decl?.start+(decl?.body.indexOf("\n  decide\n")??-1)+3;
    ck("spans","allowed_leaf_"+i,d.old_text==="decide"&&d.new_text==="decide +kernel"&&d.old_start===expected&&d.old_end===d.old_start+6);
    ck("spans","offset_"+i,d.new_start===d.old_start+offset&&d.new_end===d.new_start+14&&old.slice(d.old_start,d.old_end)===d.old_text&&cur.slice(d.new_start,d.new_end)===d.new_text);
    offset+=8;
  }
  for(const d of [...D.spans].reverse()){forward=forward.slice(0,d.old_start)+d.new_text+forward.slice(d.old_end);reverse=reverse.slice(0,d.new_start)+d.old_text+reverse.slice(d.new_end);}
  ck("delta","forward",forward===cur);ck("delta","inverse",reverse===old);
  ck("delta","3832_byte_increment",I.successor_source.identity.bytes-I.basis_source.identity.bytes===3832);
  ck("declarations","968_literal_names",od.length===968&&nd.length===968&&eq(od.map(x=>x.name),nd.map(x=>x.name)));
  for(const d of od){const n=nm.get(d.name);ck("headers",d.name,n&&d.header===n.header);ck("bodies",d.name,n&&(ns.has(d.name)?n.body===d.body.replace("\n  decide\n","\n  decide +kernel\n"):n.body===d.body));}
  for(const [name,pred] of [["public",d=>!d.kind.startsWith("private")],["data",d=>/\bdef\b/.test(d.kind)],["negative_history",d=>/^h10_negative_\d+$/.test(d.name)]])ck("literal",name,od.filter(pred).every(d=>d.body===nm.get(d.name)?.body));
  ck("literal","402_negative_proofs",od.filter(d=>/^h10_negative_\d+$/.test(d.name)).length===402);
  ck("literal","row35_parent_reuse",om.get("h3_inverse_row_35")?.body===nm.get("h3_inverse_row_35")?.body&&nm.get("h3_inverse_row_35")?.body.includes("exact ⟨alias_predecessor_list, alias_parent_predecessor_list⟩"));
  ck("literal","options",eq(old.split("\n").filter(l=>l.startsWith("set_option ")),cur.split("\n").filter(l=>l.startsWith("set_option "))));
  ck("literal","sole_import",eq(cur.split("\n").filter(l=>l.startsWith("import ")),["import P196.OriginalCountObserver.ThirdModElevenAliasExclusion"]));
  ck("audits","22_source_reports",audits(old).length===22&&eq(audits(old),audits(cur)));
  ck("audits","imported_order",eq(audits(I.imported_audit.text),I.ordered_audits)&&I.ordered_audits.length===22);
  ck("audits","source_qualified_order",eq(audits(cur).map(n=>"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine."+n),I.ordered_audits));
  ck("mode","479_kernel_calls",(cur.match(/\bdecide \+kernel\b/g)??[]).length===479);
  ck("mode","no_native_or_bypass",!/\bnative_decide\b|\bdecide \+native\b|\bsorry\b|\badmit\b|\bunsafe\b|\baxiom\b/.test(cur));
  ck("plan","saved_plan_identity",I.saved_plan.identity.git_blob==="466d25a308331cfbd008001b4b1a459c1f1a980d");
  ck("plan","39_402_data",plan.rows.length===39&&plan.negative_nodes.length===402&&plan.negative_covers.length===402&&plan.bounds.no_new_inverse_enumeration===true);
  const decode=w=>{const t=w.at(-1),ps=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),v=t==="A"?"none":"some "+((t.charCodeAt(0)-66)*2);return "⟨["+ps.join(", ")+"], "+v+"⟩";};
  for(let i=0;i<plan.rows.length;i++){const r=plan.rows[i],d=nm.get("h3_inverse_row_"+String(i).padStart(2,"0"));ck("saved_rows","row_"+i,d&&d.header.includes(decode(r.word))&&d.header.includes(decode(r.parent))&&d.header.includes(decode(r.grandparent)));}
  for(let i=0;i<plan.negative_covers.length;i++){const r=plan.negative_covers[i],d=nm.get("h10_parent_cover_"+String(i).padStart(3,"0"));ck("saved_covers","cover_"+i,d&&d.header.includes("(predecessors "+decode(r.word)+").all")&&r.valid_mod11_candidates.every(w=>d.header.includes(decode(w))));}
  ck("failure","exact_consumed_source",F.exact_source_utf8===old&&eq(F.source,I.basis_source.identity));
  ck("failure","one_timeout",F.invocations===1&&F.stages?.compile?.exit_code===-9&&F.stages.compile.wall_timeout===true&&F.stages.compile.elapsed_seconds===1200.169415686);
  ck("failure","empty_streams",F.stages.compile.stdout===""&&F.stages.compile.stderr==="");
  ck("failure","no_object_later_stages",F.object===undefined&&eq(Object.keys(F.stages),["compile"]));
  ck("failure","honest_unmeasured_boundaries",D.no_timeout_site_localized===true&&D.no_speedup_measured===true);
  ck("parent","exact_accepted_d434",P.exact_source_utf8===I.parent_source.text&&eq(P.source,I.parent_source.identity)&&I.parent_source.identity.git_blob==="d4345497be977509ee01f9f9fad20ac249d169c5"&&P.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&P.invocations===1&&P.object?.git_blob==="e91d511e322813f0e57282bafa825828621f7b0b");
  for(const k of ["compile","official_checker","imported_axiom_audit"])ck("parent",k,P.stages[k]?.exit_code===0&&P.stages[k]?.wall_timeout===false);
  ck("runtime","exact_Words_source",W.exact_source_utf8===I.words_source.text&&eq(W.source,I.words_source.identity)&&I.words_source.identity.git_blob==="544a3eaefcee1d7be43e7379253c783bea3f09a0");
  ck("runtime","exact_Words_adoption",eq(WA.receipt,I.words_receipt.identity)&&eq(WA.source,W.source)&&WA.run_id===53228515945);
  ck("runtime","two_kernel_uses",(I.words_source.text.match(/\bdecide \+kernel\b/g)??[]).length===2);
  ck("runtime","same_Lean_Std_checker",eq(F.runtime_integrity_before,W.runtime_integrity_before)&&W.runtime_integrity_before.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  for(const k of ["compile","official_checker","imported_axiom_audit"])ck("runtime","Words_"+k,W.stages[k]?.exit_code===0&&W.stages[k]?.wall_timeout===false);
  ck("runtime","two_axiom_reports",eq(WA.ordered_audits.map(x=>x.axioms),[[],["propext"]]));
  ck("sdk","Init_Tactics_419",I.sdk_init.identity.git_blob==="9e6cd0481e279cbe64487714c4302317c99cc463");
  ck("sdk","ElabTerm_419",I.sdk_elab.identity.git_blob==="a599dfc05b00e42c63ecd7398eb9a39140a891c0");
  const sdk=I.sdk_elab.text,ks=sdk.slice(sdk.indexOf("  doKernel (expectedType"),sdk.indexOf("  diagnose {α"));
  ck("sdk","kernel_branch",sdk.includes("else if cfg.kernel then\n      doKernel expectedType"));
  ck("sdk","same_proof_checked_aux",ks.includes("let pf ← mkDecideProof expectedType")&&ks.includes("mkAuxLemma lemmaLevels expectedType pf")&&ks.includes("return mkConst lemmaName"));
  ck("sdk","no_native_in_kernel",!ks.includes("addAndCompile")&&!ks.includes("elabNativeDecideCore")&&!ks.includes("ofReduceBool"));
  ck("sdk","default_extra_whnf",sdk.includes("let r ← withAtLeastTransparency .default <| whnf s"));
  ck("sdk","documented_single_reduction",I.sdk_init.text.includes("it reduces the `Decidable` instance only once instead of twice."));
  ck("graph","13_accepted_prerequisites",I.current_graph.prerequisite_count===13&&I.current_graph.qualified_prerequisite_count===13&&I.current_graph.pending_prerequisite_count===0);
  ck("graph","fresh_current_subject",eq(I.current_graph.project_nodes.at(-1).identity,I.successor_source.identity)&&I.current_graph.subject_native_entries===0);
  ck("graph","sole_d434_parent",I.current_graph.project_nodes.at(-2).identity.git_blob===I.parent_source.identity.git_blob&&eq(I.current_graph.project_nodes.at(-1).imports,["P196.OriginalCountObserver.ThirdModElevenAliasExclusion"]));
  return {schema:"ENV_H10_KERNEL_REPAIR_STATIC_CHECKS_V1",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,source:I.successor_source.identity,changed_private_certificates:479,unchanged_declarations:489,native_executed:false,semantic_inverse_enumeration:false};
}
