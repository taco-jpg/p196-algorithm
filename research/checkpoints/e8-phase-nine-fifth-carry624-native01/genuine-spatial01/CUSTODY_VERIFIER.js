function verifyFifthAuthorCustody(I,pinText,treeHash){
 const checks=[],C=(name,pass,detail={})=>checks.push({name,pass:Boolean(pass),...detail});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const tidy=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}),sort=es=>es.map(tidy).sort((a,b)=>a.path.localeCompare(b.path));
 const m=I.manifest,c=I.custody,a=I.author,w=I.whole,h=I.handoff,packet=I.packet;
 C("inventory:72",m.files.length===72&&m.payload_count===72&&I.readbacks.length===72);
 C("inventory:exact_total_bytes",m.files.reduce((n,x)=>n+x.pin.bytes,0)===12401005&&m.payload_bytes===12401005);
 C("inventory:71unique",new Set(m.files.map(x=>x.pin.git_blob)).size===71&&m.unique_blob_count===71);
 C("inventory:paths_unique",new Set(m.files.map(x=>x.path)).size===72);
 for(const f of m.files){const b=I.blobs[f.pin.git_blob],rr=I.readbacks.find(x=>x.path===f.path);C("full_pin:"+f.role,!!b&&eq(pinText(b.text),f.pin));C("readback_record:"+f.role,!!rr&&eq(rr.pin,f.pin)&&rr.complete_ordinary_readback===true);}
 for(const p of packet.members){C("packet_manifest:"+p.role,m.files.some(f=>f.path===p.path&&eq(f.pin,p.pin)));}
 C("packet_manifest:exact_packet",m.files.some(f=>f.role==="packet"&&f.path===packet.checkpoint+"/AUTHOR_PACKET.json"&&eq(f.pin,I.packet_pin)));
 C("custody:candidate",c.candidate===I.current.commit.sha&&c.tree===I.current.commit.tree.sha&&c.parent===I.current.parent.sha&&c.parent_tree===I.current.parent.tree.sha);
 C("custody:packet_manifest",eq(c.packet,I.packet_pin)&&eq(c.manifest,I.manifest_pin));
 for(const [key,pin]of Object.entries(I.authority_pins))C("custody:authority:"+key,eq(c[key],pin));
 C("custody:complete_counts",c.payload_count===72&&c.payload_bytes===12401005&&c.unique_blob_count===71&&c.ordinary_candidate_additions===66&&c.opaque_existing_aliases===1&&c.original_graft_files===381&&c.complete_changed_nodes===18&&c.checkout_leaves===98);
 C("custody:uncompiled",c.native_result===null&&c.native_acceptance===null&&c.root_exclusive_activation===true&&c.original_requests===0&&c.opaque_body_reads===0&&c.local_remote_gets===0&&c.ref_writes===0&&c.native_runs===0);
 C("author:unchanged",a.blockers.length===0&&a.source_changes.length===0&&a.control_changes_after_packet.length===0);
 C("author:static_counts",I.static_checks.failed===0&&I.static_checks.passed===1472&&I.static_checks.checks.every(x=>x.pass));
 C("author:whole_counts",I.whole_checks.failed===0&&I.whole_checks.passed===5687&&I.whole_checks.checks.every(x=>x.pass));
 C("whole:bound_subject",w.complete_overlay.commit===I.current.commit.sha&&w.complete_overlay.tree===I.current.commit.tree.sha&&w.complete_overlay.parent===I.current.parent.sha);
 C("whole:no_unlisted_edit",w.counts.overwrites===0&&w.counts.deletions===0&&w.counts.unlisted_changes===0&&w.counts.total_added_leaves===448);
 for(const n of w.complete_overlay.nodes){const q=I.current.nodes.find(x=>x.path===n.path);C("whole:current_node:"+n.path,!!q&&n.sha===q.after.sha&&eq(sort(n.fresh_complete_metadata.tree),sort(q.after.tree)));}
 for(const r of w.runtime_checkout_rows){const q=I.checkout.current.find(x=>x.expected.path===r.path);C("whole:runtime:"+r.path,!!q&&eq(tidy(q.current.entry),tidy(r.entry)));}
 C("original:exact_graft",w.original_subtree.file_count===381&&w.original_subtree.tree==="2626c2b5b25da974350ff5b8a50c5dcc2200fec5"&&eq(w.original_subtree.root_source_authority,I.actual_admission_pin));
 C("recovery:explicit_qualification",I.recovery.all_controls_source_and_packet_unchanged===true&&I.recovery.qualification.includes("404 is not treated as proof")&&I.recovery.current_candidate.commit===I.current.commit.sha);
 const pub=I.publication;
 C("publication:sole_parent",pub.commit.parents.length===1&&pub.commit.parents[0].sha===I.current.commit.sha&&pub.commit.tree.sha===h.publication.evidence_tree);
 C("publication:8additions6nodes",pub.edits.length===8&&pub.nodes.length===6);
 for(const n of pub.nodes){C("publication:canonical:"+n.path,n.after.truncated===false&&treeHash(n.after.tree)===n.after.sha);const exp=new Map(n.before.tree.map(e=>[e.path,tidy(e)]));
 const prefix=n.path?n.path+"/":"";
 for(const e of pub.edits.filter(e=>e.path.startsWith(prefix))){const rel=e.path.slice(prefix.length);if(!rel.includes("/")){C("publication:absent:"+e.path,!exp.has(rel));exp.set(rel,tidy({...e,path:rel}));}else{const name=rel.split("/")[0],child=pub.nodes.find(x=>x.path===prefix+name);if(!child)throw Error("Missing closure child");exp.set(name,{path:name,mode:"040000",type:"tree",sha:child.after.sha});}}
 C("publication:exact_overlay:"+n.path,eq(sort([...exp.values()]),sort(n.after.tree)));
 }
 const failed=checks.filter(x=>!x.pass);return{schema:"e8-fifth-native01-genuine-author-custody-checks-v1",checks,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed};
}
