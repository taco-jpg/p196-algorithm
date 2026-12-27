function checkReceiverBinding(I,H){
 const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),n=x=>Array.isArray(x)?x.map(n):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,n(x[k])])):x,eq=(a,b)=>JSON.stringify(n(a))===JSON.stringify(n(b)),A=I.author_seal,S=p=>A.files[p].content,J=p=>JSON.parse(S(p));
 c("actual_binding_sole_source_parent",A.binding_metadata.sha===A.binding_commit&&eq(A.binding_metadata.parents.map(x=>x.sha),[I.source_commit]));
 c("actual_final_sole_binding_parent",A.final_metadata.sha===A.final_commit&&eq(A.final_metadata.parents.map(x=>x.sha),[A.binding_commit]));
 c("exact_binding24_delta",A.binding_delta.length===24&&A.binding_delta.filter(x=>x.status==="added").length===22&&eq(A.binding_delta.filter(x=>x.status==="modified").map(x=>x.path.slice(I.prefix.length+1)).sort(),["READINESS.json","REVIEW_CONTRACT.json"]));
 c("exact_final_receipt_addition",A.final_delta.length===1&&A.final_delta[0].status==="added"&&A.final_delta[0].path===I.prefix+"/author/PUBLICATION_READBACK.json");
 c("exact25_read_versions",Object.keys(A.files).length===25&&[...A.binding_delta,...A.final_delta].every(x=>A.files[x.path.slice(I.prefix.length+1)]?.pin.git_blob===x.after.sha));
 for(const[p,f]of Object.entries(A.files)){
  c("sealed_whole_file:"+p,eq(H(f.content),f.pin));const o=f.origin;
  c("sealed_tree_path:"+p,o.commit===A.final_commit&&o.entry.sha===f.pin.git_blob&&o.entry.size===f.pin.bytes&&o.path===I.prefix+"/"+p&&o.parents[0].tree===A.final_metadata.tree.sha&&o.parents.slice(0,-1).every((x,i)=>x.entry.sha===o.parents[i+1].tree));
 }
 const contract=J("REVIEW_CONTRACT.json"),ready=J("READINESS.json"),m=J("author/INPUT_MANIFEST.json"),r=J("author/CORE_READBACK_RECEIPT.json"),pub=J("author/PUBLICATION_READBACK.json"),d=J("author/BINDING_DELTA.json");
 c("current_contract_source",contract.reviewed_source_commit===I.source_commit&&contract.status==="AUTHOR_COMPLETE_AWAITING_TWO_CURRENT_CONTROLS");
 c("current_readiness_unarmed",ready.source_core===I.source_commit&&ready.activation_base===null&&ready.current_root_review===null&&ready.current_independent_review===null);
 for(const[p,keys]of [["REVIEW_CONTRACT.json",["status","reviewed_source_commit"]],["READINESS.json",["status","source_core"]]]){
  const before=JSON.parse(I.files[p].content),after=J(p);for(const k of keys){delete before[k];delete after[k];}c("only_identity_status_change:"+p,eq(before,after));c("literal_retained_core:"+p,S("author/core/"+p)===I.files[p].content);
 }
 c("both_whole_binding_frames",d.frames.length===2&&d.frames.every(x=>x.before===I.files[x.path].content&&x.after===S(x.path)&&eq(H(x.before),x.before_pin)&&eq(H(x.after),x.after_pin)));
 c("core_metadata_matches_actual",eq(r.metadata,I.metadata.core)&&eq(r.parent_metadata,I.metadata.parent)&&eq(r.actual_delta,I.metadata.core_delta));
 c("core59_readback_pins",r.complete_text_readbacks.length===59&&r.complete_text_readbacks.every(x=>eq(x.pin,H(I.files[x.path].content))&&x.binding.entry.sha===x.pin.git_blob&&x.origin.commit===I.source_commit));
 c("manifest_exact59",m.input_count===59&&eq(m.files.map(x=>x.path).sort(),Object.keys(I.files).sort())&&m.files.every(x=>eq(x.pin,I.files[x.path].pin)&&x.origin.commit===I.source_commit));
 c("manifest_historical_read_mapping",m.files.every(x=>x.read_path===(["REVIEW_CONTRACT.json","READINESS.json"].includes(x.path)?"author/core/"+x.path:x.path)));

 const rd=J("author/RECEIVER_DELTA.json");let forward=I.files["baseline/receive_three.py"].content,inverse=I.files["receive_originals.py"].content,unique=true;
 for(const f of rd.frames){unique=unique&&forward.split(f.before).length===2;forward=forward.replace(f.before,f.after);}for(const f of [...rd.frames].reverse()){unique=unique&&inverse.split(f.after).length===2;inverse=inverse.replace(f.after,f.before);}
 c("seven_exact_receiver_forward_inverse",rd.frames.length===7&&unique&&forward===I.files["receive_originals.py"].content&&inverse===I.files["baseline/receive_three.py"].content);
 const wd=J("author/WORKFLOW_DELTA.json");c("workflow_whole_before_after",wd.before===I.files["baseline/workflow_candidate.yml.txt"].content&&wd.after===I.files["workflow_candidate.yml.txt"].content&&eq(H(wd.before),wd.before_pin)&&eq(H(wd.after),wd.after_pin));
 c("author_receipt_actual_metadata",eq(pub.source_core,I.metadata.core)&&eq(pub.author_binding,A.binding_metadata));
 c("author_receipt_exact_deltas",eq(pub.source_delta,I.metadata.core_delta)&&eq(pub.author_delta,A.binding_delta));
 c("author_receipt59_24_readback",pub.source_full_reads.length===59&&pub.author_full_reads.length===24&&pub.source_full_reads.every(x=>eq(x.pin,I.files[x.path].pin))&&pub.author_full_reads.every(x=>eq(x.pin,A.files[x.path].pin)));
 c("author_counts_separate",pub.counts.author_static_checks===331&&pub.counts.boundary_models===70&&pub.counts.current_binding_checks===32&&pub.counts.failures===0&&pub.counts.full_file_version_reads===83);
 c("all84_versions_current",Object.keys(I.files).length+Object.keys(A.files).length===84);
 const e=I.external_files.baseline_original_six; c("original93_missing_supplier_receipt_pin",eq(H(e.content),e.pin)&&e.origin.commit==="23037a5addc429ad0e9b5c5aac136cce4a4fdf1c"&&e.origin.entry.sha===e.pin.git_blob&&e.origin.entry.size===e.pin.bytes);
 const old=JSON.parse(e.content),t=old.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile");
 c("original93_supplier_acceptance",old.identity.run_id===51951601528&&old.transcript_valid===true&&t.source_bytes===9269&&t.source_sha256==="0f86d682d25ba497c7ae7a37e8001f7c51b2cbbad2ad0c31410a51e57ffa8aec"&&t.object.bytes===781112&&t.object.sha256==="102b3d849e1f18aac75840632672b592fe6acab41c4424229d09eab83263e0b1");
 c("reviewer_correction_does_not_edit_candidate",I.reviewer_schema_correction.candidate_changed===false&&I.reviewer_schema_correction.initial_checks.filter(x=>!x.pass).length===5);
 return out;
}
