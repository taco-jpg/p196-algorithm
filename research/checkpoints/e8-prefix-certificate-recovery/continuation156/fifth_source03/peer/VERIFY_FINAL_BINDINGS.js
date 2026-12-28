function verifyFifth03FinalBindings(E,I,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ok(n,t,d){if(!t)throw Error(n);checks.push({check:n,result:"PASS",detail:d});}
 for(const[k,r]of Object.entries(E))ok("full exact final metadata "+k,eq(G.textPin(r.text),r.pin),r.pin);
 const h=JSON.parse(E.handoff.text),m=JSON.parse(E.manifest.text),c=JSON.parse(E.custody.text),a=JSON.parse(E.author.text),r=JSON.parse(E.readbacks.text),p=JSON.parse(E.author_detached_publication.text);
 ok("selected handoff manifest and custody pins",eq(h.manifest,E.manifest.pin)&&eq(h.custody,E.custody.pin)&&eq(h.author,E.author.pin)&&eq(h.full_readbacks,E.readbacks.pin)&&eq(h.detached_evidence.complete_publication,E.author_detached_publication.pin),{candidate:h.candidate.commit});
 ok("same candidate in all current metadata",[m,c,a].every(x=>eq(x.candidate,h.candidate))&&r.candidate===h.candidate.commit,h.candidate);
 ok("same selected packet in all current metadata",[m,c,a,r].every(x=>eq(x.packet,h.packet)),h.packet);
 ok("manifest and custody body bindings",eq(m.author,h.author)&&eq(m.whole,h.whole)&&eq(m.complete_readbacks,h.full_readbacks)&&eq(c.author,h.author)&&eq(c.whole,h.whole)&&eq(c.manifest,h.manifest)&&eq(c.readbacks,h.full_readbacks),{manifest:h.manifest,custody:h.custody});
 ok("100 complete primary payloads",m.primary_payload_count===100&&m.primary_payloads.length===100&&m.primary_payload_bytes===10942126&&m.primary_payloads.reduce((s,x)=>s+x.pin.bytes,0)===10942126,{count:100,bytes:10942126});
 ok("19 complete inherited ordinary payloads",m.inherited_ordinary_count===19&&m.inherited_ordinary_inputs.length===19&&m.inherited_ordinary_bytes===548575&&m.inherited_ordinary_inputs.reduce((s,x)=>s+x.pin.bytes,0)===548575,{count:19,bytes:548575});
 ok("readback inventory is exactly the full manifest",eq(r.records,[...m.primary_payloads,...m.inherited_ordinary_inputs])&&r.records.every(x=>x.full_ordinary_readback===true),{records:r.records.length});
 ok("reported readback checks remain qualified author evidence",r.check_count===476&&r.checks.length===476&&r.failed===0&&r.checks.every(x=>x.pass===true)&&m.readback_check_count===476,{count:476,independent_reclassification:false});
 ok("author static and whole count binding",a.static_check_count===1683&&a.whole_check_count===4208&&a.check_count===5891&&a.failed===0&&a.findings_count===17,{author_static:1683,author_whole:4208,findings:17});
 ok("author and custody selected current source",[a.source,c.source].every(x=>eq(x,h.source.current)),h.source.current);
 ok("author and custody selected existing closed genuine",eq(a.source_genuine,h.source.independent_review)&&eq(c.source_review,h.source.independent_review)&&eq(a.source_custody,h.source.full_custody)&&eq(c.source_custody,h.source.full_custody),{source_review:h.source.independent_review,source_custody:h.source.full_custody});
 ok("exact control structural counts",h.counts.signature_count===42&&h.counts.whole_functions_unchanged===40&&h.counts.changed_functions===2&&h.counts.driver_groups===15&&h.counts.workflow_groups===8&&h.counts.workflow_regions===76&&eq(h.counts.json_groups,{outer:4,proof_plan:4,static:3,descriptor:6}),h.counts);
 ok("exact 98 additions 33 nodes and 129 checkout consumers",[a,c].every(x=>x.ordinary_additions===98&&x.changed_nodes===33&&x.runtime_paths===129)&&a.inherited_runtime_paths===101&&a.new_runtime_paths===28,{additions:98,nodes:33,runtime:129,inherited:101,new:28});
 ok("one module two endpoints and exact 104 of 624 input",[a,c].every(x=>x.source_modules===1||x.target_modules===1)&&a.printed_endpoints===2&&c.printed_endpoints===2&&a.required_records===104&&c.required_records===104&&a.accepted_input_records===624&&c.accepted_input_records===624,{modules:1,endpoints:2,required:104,input:624});
 const nulls=["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","native_result"];
 ok("actual source and native result remain unproduced",[h,a,c].every(x=>nulls.every(k=>x[k]===null)),{null_fields:nulls});
 ok("uncompiled source qualification retained",a.compiled===false&&c.compiled===false&&m.compiled===false,{compiled:false});
 ok("source bytes unchanged after genuine",a.source_changes_after_review===0&&c.source_changes_after_review===0&&h.detached_evidence.source_bytes_changed===0&&h.detached_evidence.runtime_bytes_changed===0,{source_changes:0,runtime_child_changes:0});
 ok("author actions are source-only",[h,a,c].every(x=>Object.values(x.actions).every(v=>v===0))&&m.original_requests===0&&m.opaque_body_reads===0,{no_originals:true,no_runtime:true,no_refs:true});
 ok("fixed ROOT154 author parent",h.candidate.parent===I.ids.parent&&h.candidate.parent_tree===I.ids.parent_tree&&h.candidate.parent==="bafd50813c98dc45be5f1ec3d965a9d683d4f244",{parent:h.candidate.parent,tree:h.candidate.parent_tree});
 ok("author evidence publication names sole candidate parent",p.candidate.commit===h.detached_evidence.commit&&p.candidate.tree===h.detached_evidence.tree&&p.candidate.parent===h.candidate.commit&&p.ordinary_additions.length===5&&p.complete_changed_nodes.length===4,{commit:h.detached_evidence.commit,files:5,nodes:4});
 return{schema:"p196.fifth-source03-prepare-independent-final-bindings.v1",status:"PASS",check_count:checks.length,checks};
}
