(function verifyUpperSuccessCollectorWhole(I,D,G,H){
 const checks=[],physical=[],paths=[],c=(name,ok,detail=null)=>checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});
 const J=r=>JSON.parse(D[r].text), eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)), norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 for(const [role,p]of Object.entries(I.inputs)){const d=D[role];c("input.present."+role,!!d);if(!d)continue;const q=G.textPin(d.text);c("input.git."+role,q.git_blob===p.git_blob);c("input.sha256."+role,q.sha256===p.sha256);c("input.bytes."+role,q.bytes===p.bytes);}
 const cfg=J("config"),ns=J("namespace"),plan=J("treePlan"),pin=J("canonicalPlanInputs"),packet=J("packet"),co=J("checkout"),pre=J("treePrecheckReceipt"),pub=J("treeCreateReceipt"),cr=J("candidateReceipt"),st=J("staticChecks02");
 c("fixed.parent.commit",cfg.fixed_parent.commit==="e47d88f5d54af1cebb101148ddd052138a93bbd0");
 c("fixed.parent.tree",cfg.fixed_parent.tree==="50af96afaf7a81324d27cd7938ac732e2ae2d241");
 c("selected.candidate",cr.commit.sha===I.candidate.commit);
 c("selected.tree",cr.commit.tree.sha===I.candidate.tree);
 c("candidate.sole.parent",cr.commit.parents.length===1&&cr.commit.parents[0].sha===cfg.fixed_parent.commit);
 c("candidate.actual.response",eq(H.unwrap(cr.readback_response),cr.commit));
 c("candidate.create.response",H.unwrap(cr.create_response).sha===cr.commit.sha);
 c("candidate.request",cr.request.parent_sha===cfg.fixed_parent.commit&&cr.request.tree_sha===I.candidate.tree);
 c("parent.actual.commit",ns.parent_commit.sha===cfg.fixed_parent.commit&&ns.parent_commit.tree.sha===cfg.fixed_parent.tree);
 c("plan.parent",eq(plan.parent,cfg.fixed_parent)&&eq(pin.parent,cfg.fixed_parent));
 c("plan.tree",plan.tree===I.candidate.tree);
 c("plan.complete.reproduction",JSON.stringify(eval(D.canonicalPlanner.text)(pin,G),null,2)+"\n"===D.treePlan.text);
 c("plan.expected.counts",plan.writes.length===52&&plan.changed_nodes.length===10&&plan.node_count===10);
 c("plan.preservation.flags",plan.no_overwrites&&plan.no_deletions&&plan.no_reports_changes&&plan.opaque_aliases===0&&plan.grafts.length===0);
 const actual={},byPath=new Map(),parent=ns.complete_nodes;
 for(const [sha,n]of Object.entries(parent)){c("parent.complete."+sha,n.sha===sha&&n.truncated===false);c("parent.hash."+sha,G.treeHash(n.tree)===sha);c("parent.unique."+sha,new Set(n.tree.map(e=>e.path)).size===n.tree.length);}
 c("plan.parent.complete",eq(plan.parent_nodes,parent)&&eq(pin.parent_nodes,parent));
 c("publication.observation.count",pub.observations.length===10&&pre.observations.length===10);
 let created=0,reused=0;
 for(const p of plan.changed_nodes){
   const r=pub.observations.find(x=>x.path===p.path),b=pre.observations.find(x=>x.path===p.path);
   c("node.observed."+p.path,!!r&&r.sha===p.after_sha&&!!b&&b.sha===p.after_sha);if(!r||!b)continue;
   const n=r.node;
   c("node.complete."+p.path,n.sha===p.after_sha&&n.truncated===false);
   c("node.hash."+p.path,G.treeHash(n.tree)===p.after_sha);
   c("node.exact.entries."+p.path,eq(n.tree.map(norm),p.entries.map(norm)));
   c("node.unique."+p.path,new Set(n.tree.map(e=>e.path)).size===n.tree.length);
   c("node.parent.entries."+p.path,p.before_sha?eq(p.before_entries.map(norm),parent[p.before_sha].tree.map(norm)):p.before_entries.length===0);
   if(r.status==="REUSED_EXACT_EXISTING_NODE"){reused++;c("node.reuse.existing."+p.path,b.status==="EXACT_EXISTING_NODE_REUSE"&&eq(b.node,n)&&!r.create_response);c("node.reuse.actual."+p.path,eq(H.unwrap(b.raw),n));}
   else{created++;c("node.create.precheck."+p.path,b.status==="NOT_FOUND_NO_PRIOR_CREATE_BY_THIS_AUTHOR"&&b.raw.structuredContent.error_code==="NOT_FOUND");c("node.create.sha."+p.path,H.unwrap(r.create_response).sha===p.after_sha);c("node.readback.actual."+p.path,eq(H.unwrap(r.readback_response),n));}
   actual[p.after_sha]=n;byPath.set(p.path,p);
 }
 c("node.creates.once",created===9&&reused===1&&pub.duplicate_creates===0);
 c("root.actual.complete",!!actual[I.candidate.tree]&&G.treeHash(actual[I.candidate.tree].tree)===I.candidate.tree);
 const writes=new Map(plan.writes.map(w=>[w.path,w]));
 c("writes.unique",writes.size===52);
 function resolve(root,nodes,path){
   let sha=root,parts=path.split("/"),chain=[];
   for(let i=0;i<parts.length;i++){const n=nodes[sha];if(!n)return{missing_node:sha,chain};const e=n.tree.find(x=>x.path===parts[i]);if(!e)return{absent:true,chain};chain.push({tree:sha,path:parts[i],mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})});if(i===parts.length-1)return{entry:e,chain};if(e.type!=="tree"||e.mode!=="040000")return{invalid_ancestor:e,chain};sha=e.sha;}
 }
 const allNodes={...parent,...actual};
 for(const p of plan.changed_nodes){
   const n=actual[p.after_sha],bm=new Map(p.before_entries.map(e=>[e.path,e])),am=new Map(n.tree.map(e=>[e.path,e]));
   for(const e of p.before_entries){
     const a=am.get(e.path),full=p.path?p.path+"/"+e.path:e.path;
     c("preserve.present."+full,!!a);if(!a)continue;
     c("preserve.mode.type."+full,a.mode===e.mode&&a.type===e.type);
     if(a.sha===e.sha){c("preserve.sha."+full,true);if(e.size!==undefined)c("preserve.size."+full,a.size===e.size);}
     else{const q=byPath.get(full);c("preserve.only.changed.tree."+full,e.type==="tree"&&!!q&&q.before_sha===e.sha&&q.after_sha===a.sha);}
   }
   for(const e of n.tree)if(!bm.has(e.path)){
     const full=p.path?p.path+"/"+e.path:e.path,w=writes.get(full),sub=byPath.get(full);
     c("add.only.planned."+full,w?e.type==="blob"&&e.mode===w.mode&&e.sha===w.sha&&e.size===w.bytes:e.type==="tree"&&e.mode==="040000"&&!!sub&&sub.before_sha===null&&sub.after_sha===e.sha);
   }
 }
 for(const w of plan.writes){
   const a=resolve(I.candidate.tree,allNodes,w.path),b=resolve(cfg.fixed_parent.tree,parent,w.path),d=D[w.role];
   c("leaf.parent.absent."+w.path,b.absent===true&&!b.missing_node&&!b.invalid_ancestor);
   c("leaf.ordinary."+w.path,w.mode==="100644"&&w.type==="blob"&&w.opaque===false&&!!d);
   c("leaf.physical."+w.path,!!a.entry&&a.entry.mode===w.mode&&a.entry.type===w.type&&a.entry.sha===w.sha&&a.entry.size===w.bytes);
   const q=d&&G.textPin(d.text);c("leaf.body."+w.path,!!q&&q.git_blob===w.sha&&q.sha256===w.sha256&&q.bytes===w.bytes);
   c("leaf.allowed.namespace."+w.path,w.path===cfg.workflow_path||w.path.startsWith(cfg.control_directory+"/")||w.path.startsWith(cfg.checkpoint+"/"));
   paths.push({path:w.path,role:w.role,pin:q,chain:a.chain});
 }
 c("packet.complete.writes",eq(packet.candidate_additions_excluding_this_packet,plan.writes.filter(w=>w.role!=="packet")));
 c("packet.self.path",writes.get(packet.candidate_packet_path)?.sha===I.inputs.packet.git_blob);
 c("packet.count",packet.candidate_count_including_packet===52);
 c("packet.controls.current",packet.branch===cfg.branch&&packet.workflow===cfg.workflow_path&&packet.ci===cfg.control_directory&&packet.checkpoint===cfg.checkpoint);
 c("runtime.count",co.paths.length===2&&co.runtime_paths===2&&co.opaque_runtime_paths===0&&co.source_helpers===0);
 for(const p of co.paths){const a=resolve(I.candidate.tree,allNodes,p.path),q=G.textPin(D[p.role].text);c("runtime.path."+p.role,!!a.entry&&a.entry.sha===p.pin.git_blob&&a.entry.size===p.pin.bytes&&a.entry.mode===p.mode&&a.entry.type===p.type);c("runtime.fullbody."+p.role,eq(q,p.pin));physical.push({path:p.path,role:p.role,pin:p.pin,mode:p.mode,type:p.type,chain:a.chain});}
 c("runtime.workflow.path",co.paths.find(p=>p.role==="workflow").path===cfg.workflow_path);
 c("runtime.publisher.path",co.paths.find(p=>p.role==="publisher").path===cfg.control_directory+"/publish_original_artifacts.py");
 c("runtime.workflow.publisher.call",D.workflow.text.includes(cfg.control_directory+"/publish_original_artifacts.py"));
 c("runtime.workflow.publisher.sha",D.workflow.text.includes(I.inputs.publisher.sha256));
 c("runtime.workflow.publisher.bytes",D.workflow.text.includes(String(I.inputs.publisher.bytes)));
 c("reports.root.unchanged",resolve(I.candidate.tree,allNodes,"reports").entry.sha===resolve(cfg.fixed_parent.tree,parent,"reports").entry.sha);
 c("static.current.pass",st.status==="PASS"&&st.passed===624&&st.failed===0&&st.checks.every(x=>x.status==="PASS"));
 c("no.external.actions",cr.ref_mutations===0&&cr.runtime_actions===0&&cr.original_requests===0&&plan.ref_mutations===0&&plan.runtime_actions===0&&plan.original_requests===0&&pub.ref_actions===0&&pub.original_requests===0);
 c("no.premature.admission",cfg.actual_collector_run===null&&cfg.actual_publication===null&&cfg.actual_native_admission===null&&cfg.new_runtime_map===null&&cfg.new_kernel_credit===0);
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:"p196.upper-tail-native03-first-success-collector01-whole-verification.v1",status:failed?"FAIL":"PASS",passed:checks.length-failed,failed,candidate:I.candidate,parent:cfg.fixed_parent,checks,summary:{additions:52,changed_nodes:10,created_once:created,reused_known:reused,overwrites:0,deletions:0,reports_changes:0,runtime_paths:2,opaque_reads:0,original_requests:0,ref_mutations:0,runtime_actions:0},physical_paths:physical,all_physical_additions:paths};
})
