function verifyQ13SourceCollectorCandidate(I,H,G,planner){
 const checks=[],ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}),norm=es=>es.map(clean).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const plan=I.plan,c=I.candidate,parent=I.parent,packet=JSON.parse(I.packet_text);
 ck("selected-candidate",c.sha===I.candidate_sha&&c.tree.sha===plan.predicted_tree&&c.parents.length===1&&c.parents[0].sha===plan.parent.commit);
 ck("fixed-parent",parent.sha===plan.parent.commit&&parent.tree.sha===plan.parent.tree);
 ck("packet-exact",eq(G.textPin(I.packet_text),I.packet_pin));
 const reproduced=planner(plan.parent,plan.entries,I.base_nodes,G);ck("pure-complete-plan-reproduction",eq(reproduced,plan));
 ck("51-unique-additive-ordinary-leaves",plan.entries.length===51&&new Set(plan.entries.map(e=>e.path)).size===51&&plan.entries.every(e=>e.mode==="100644"&&e.type==="blob"));
 ck("8-complete-current-nodes",plan.nodes.length===8&&Object.keys(I.actual_nodes).length===8);
 const byPath=Object.fromEntries(plan.nodes.map(n=>[n.path,n]));
 for(const n of plan.nodes){
  const a=I.actual_nodes[n.sha];ck("node-complete:"+n.path,a?.sha===n.sha&&a.truncated===false);
  ck("node-hash:"+n.path,G.treeHash(a.tree)===n.sha);
  ck("node-exact-full-entries:"+n.path,eq(norm(a.tree),norm(n.entries)));
  ck("node-parent-canonical:"+n.path,n.parent_sha?G.treeHash(n.parent_entries)===n.parent_sha:n.parent_entries.length===0);
  const affected=new Set(plan.entries.filter(e=>e.path.startsWith(n.path?n.path+"/":"")).map(e=>e.path.slice(n.path?n.path.length+1:0).split("/")[0]));
  for(const old of n.parent_entries){const current=a.tree.find(e=>e.path===old.path);if(!affected.has(old.path))ck("unchanged-parent-entry:"+n.path+"/"+old.path,!!current&&eq(clean(current),clean(old)));else ck("only-ancestor-tree-updated:"+n.path+"/"+old.path,current?.type==="tree"&&current.mode==="040000");}
  for(const child of a.tree.filter(e=>e.type==="tree")){const path=n.path?n.path+"/"+child.path:child.path;if(byPath[path])ck("exact-child-link:"+path,child.sha===byPath[path].sha);}
 }
 function walk(path){
  let sha=plan.predicted_tree;const trace=[];const ps=path.split("/");
  for(let i=0;i<ps.length;i++){const node=I.actual_nodes[sha];if(!node)return{error:"missing tree "+sha,trace};const e=node.tree.find(e=>e.path===ps[i]);trace.push({tree:sha,name:ps[i],entry:e?clean(e):null});if(!e)return{error:"missing leaf",trace};if(i===ps.length-1)return{entry:clean(e),trace};if(e.type!=="tree"||e.mode!=="040000")return{error:"non-tree",trace};sha=e.sha;}
 }
 const leaves=[];
 for(const e of plan.entries){
  const actual=walk(e.path);ck("actual-leaf:"+e.path,!!actual.entry&&eq(actual.entry,clean({...e,path:e.path.split("/").at(-1)})),actual.error||null);
  const pin=I.full_body_pins[e.sha];ck("complete-ordinary-body:"+e.path,!!pin&&pin.git_blob===e.sha&&pin.bytes===e.size);
  leaves.push({path:e.path,pin,entry:actual.entry,trace:actual.trace});
 }
 const runtime=[packet.workflow,packet.control_directory+"/publish_original_artifacts.py"];
 ck("exact-two-runtime-paths",eq(packet.runtime_paths,runtime));
 for(const[path,key]of[[runtime[0],"workflow"],[runtime[1],"publisher"]]){const a=walk(path);ck("runtime:"+key,a.entry?.sha===packet.controls[key].git_blob&&a.entry.size===packet.controls[key].bytes&&a.entry.mode==="100644");}
 ck("packet.parent",eq(packet.candidate_parent,plan.parent));
 ck("packet.full_member_count",packet.members.length===50&&packet.ordinary_member_count===50&&packet.ordinary_member_bytes===packet.members.reduce((n,r)=>n+r.pin.bytes,0));
 for(const r of packet.members)ck("packet.member:"+r.role,plan.entries.some(e=>e.path===r.path&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes)&&eq(I.full_body_pins[r.pin.git_blob],r.pin));
 ck("packet.unique_self_leaf",plan.entries.filter(e=>e.sha===I.packet_pin.git_blob).length===1&&plan.entries.some(e=>e.path===packet.checkpoint+"/Packet.json"&&e.sha===I.packet_pin.git_blob));
 ck("all-precreate-nodes-absent",I.prechecks.observations.length===8&&I.prechecks.observations.every(r=>r.status==="ABSENT_404"));
 ck("exact-single-tree-create-response",I.tree_create.response.structuredContent?.sha===plan.predicted_tree&&!I.tree_create.response.isError);
 ck("exact-single-commit-create-response",I.commit_create.response.structuredContent?.sha===c.sha&&!I.commit_create.response.isError);
 ck("no-detached-or-ref-runtime-action",packet.detached_snapshot===null&&packet.ref_calls===0&&packet.runtime_calls===0&&packet.original_requests===0&&packet.ownlog_requests===0);
 ck("no-premature-result",packet.actual_result_tree===null&&packet.new_runtime_map===null&&packet.new_theorem_admission===null&&packet.new_kernel_credit===0);
 const failed=checks.filter(c=>!c.pass).length;
 return{schema:"p196.q13-source02-first-collector-canonical-checks.v1",status:failed?"FAIL":"PASS",candidate:c.sha,tree:plan.predicted_tree,parent:plan.parent,passed:checks.length-failed,failed,checks,complete_nodes:8,additions:51,overwrites:0,deletions:0,runtime_paths:runtime,full_leaves:leaves,tree_API_creates:1,commit_creates:1,duplicate_creates:0,ref_actions:0,original_requests:0,ownlog_requests:0,opaque_body_reads:0,detached_snapshot:null};
}