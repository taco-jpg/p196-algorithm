function verifyPostLateFinalBindings(E,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ok(n,t,d){if(!t)throw Error(n);checks.push({check:n,result:"PASS",detail:d});}
 for(const[k,r]of Object.entries(E))ok("complete final metadata "+k,eq(G.textPin(r.text),r.pin),r.pin);
 const q=k=>JSON.parse(E[k].text),h=q("handoff"),P=q("packet"),M=q("manifest"),U=q("custody"),R=q("readbacks"),W=q("whole"),D=q("author_detached");
 ok("current handoff and packet fixed parent",P.fixed_parent.commit===h.sole_parent&&P.fixed_parent.tree===h.parent_tree&&h.sole_parent==="fcd283d24b6d146fc3a0a49aadd02ab2ddbf67e9",{parent:h.sole_parent,tree:h.parent_tree});
 ok("all exact selected metadata pins",eq(h.packet,E.packet.pin)&&eq(h.manifest,E.manifest.pin)&&eq(h.custody,E.custody.pin)&&eq(h.readbacks,E.readbacks.pin)&&eq(h.whole,E.whole.pin)&&eq(h.detached.publication,E.author_detached.pin),{packet:h.packet,manifest:h.manifest,custody:h.custody});
 ok("same candidate in complete author custody",[M,U,W].every(x=>x.candidate===h.candidate&&x.tree===h.tree)&&R.candidate===h.candidate,{candidate:h.candidate,tree:h.tree});
 ok("same packet manifest and readback authority",eq(M.packet,h.packet)&&eq(U.packet,h.packet)&&eq(U.manifest,h.manifest)&&eq(U.readbacks,h.readbacks)&&eq(M.readbacks,h.readbacks),{packet:h.packet});
 const selected=P.payloads.concat([{path:P.checkpoint+"/PACKET.json",...h.packet,mode:"100644",type:"blob"}]);
 const field=r=>({path:r.path,git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes});
 ok("packet 21 payloads and one packet form candidate",P.payloads.length===21&&P.full_ordinary_payloads===22&&P.ordinary_payload_bytes_excluding_packet===P.payloads.reduce((s,r)=>s+r.bytes,0)&&P.ordinary_payload_bytes_excluding_packet===371142,{candidate_payloads:22,pre_packet_bytes:371142});
 ok("manifest candidate payloads are exact",selected.every(r=>M.payloads.some(m=>eq(field(r),field(m))))&&M.payloads.length===selected.length+1,{selected_count:selected.length,manifest_count:M.payloads.length});
 const whole=M.payloads.find(r=>!selected.some(s=>s.path===r.path));
 ok("only whole-tree body extends primary manifest",whole?.path===P.checkpoint+"/closure/WHOLE.json"&&eq({git_blob:whole.git_blob,sha256:whole.sha256,bytes:whole.bytes},h.whole),h.whole);
 ok("complete full ordinary readback record set",R.file_count===23&&R.files.length===23&&R.total_bytes===835306&&R.identity_checks===69&&R.all_pass===true&&eq(R.files.map(field),M.payloads.map(field))&&R.files.every(r=>r.full_readback===true),{files:23,bytes:835306,author_identity_checks:69});
 ok("current full custody totals",U.full_payloads===23&&U.full_bytes===835306&&h.full_payloads===23&&h.full_bytes===835306&&M.payload_count===23&&M.payload_bytes===835306,{files:23,bytes:835306});
 ok("same sole runtime path",[P.runtime_checkout_paths,U.runtime_paths].every(a=>eq(a,[P.control_prefix+"/publish_original_artifacts.py"])),{runtime_paths:1});
 ok("unchanged original reservation and consumed log qualification",h.originals_status===U.originals_status&&U.originals_status==="UNREQUESTED_ROOT_EXCLUSIVE"&&h.ownlog_status==="CONSUMED_FOREVER"&&P.original_authority===U.originals_status,{originals:h.originals_status,ownlog:h.ownlog_status});
 ok("root whole report exact subject and checks",W.parent===h.sole_parent&&W.base_tree===h.parent_tree&&W.predicted_tree===h.tree&&W.status==="PASS"&&W.check_count===210&&W.checks.length===210&&W.checks.every(c=>c.pass===true)&&W.failures.length===0&&W.overwrites===0&&W.deletions===0,{author_canonical:210,independent_fresh_canonical_reported_separately:true});
 ok("root detached report exact child",D.parent===h.candidate&&D.base_tree===h.tree&&D.candidate===h.detached.commit&&D.tree===h.detached.tree&&D.predicted_tree===h.detached.tree&&D.entries.length===4&&D.complete_nodes.length===5&&D.check_count===56&&D.checks.every(c=>c.pass===true)&&D.failures.length===0&&D.overwrites===0&&D.deletions===0,{files:4,nodes:5,author_checks:56});
 ok("author static count remains separate",h.check_count===108&&P.check_count===108&&U.static_checks===108,{author_static:108});
 ok("no actual output or theorem acceptance",U.actual_result_admission===null&&h.P196_status==="UNDECIDED"&&P.P196_status==="UNDECIDED",{actual_result_admission:null});
 ok("author and peer action boundaries unchanged",Object.values(h.actions).every(v=>v===0)&&Object.values(P.actions).every(v=>v===0)&&U.original_requests===0&&U.opaque_reads===0&&U.LOCAL_gets===0&&U.compiler===0&&U.checker===0&&U.runtime===0&&U.refs===0,{no_originals:true,no_execution:true,no_refs:true});
 return{schema:"p196.postlate-native01-collector-independent-final-bindings.v1",status:"PASS",check_count:checks.length,checks};
}
