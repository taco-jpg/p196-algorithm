(function verifyHeldCanonical(x,G,H){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(label,pass)=>checks.push({label,pass:!!pass});
 const entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),normalize=es=>es.map(entry).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const c=x.candidate,p=x.plan,packet=x.packet.value;
 ck("candidate.exact_sha",c.commit===c.commit_response.sha);
 ck("candidate.exact_tree",c.tree===c.commit_response.tree.sha&&c.tree===p.expected_tree);
 ck("candidate.single_fixed_parent",c.commit_response.parents.length===1&&c.commit_response.parents[0].sha===c.parent&&c.parent===packet.fixed_parent.commit);
 ck("parent.exact_root183",x.parent_commit.value.sha===packet.fixed_parent.commit&&x.parent_commit.value.tree.sha===p.base_tree&&p.base_tree===packet.fixed_parent.tree);
 ck("candidate.fourteen_complete_changed_nodes",x.actual_nodes.length===p.nodes.length&&p.nodes.length===14);
 const byPrefix=new Map(x.actual_nodes.map(n=>[n.prefix,n])),bySha=new Map(x.actual_nodes.map(n=>[n.sha,n]));
 for(const n of p.nodes){
  const actual=byPrefix.get(n.prefix);
  ck("node."+n.prefix+".actual_present",!!actual&&actual.sha===n.expected_tree);
  ck("node."+n.prefix+".actual_hash",!!actual&&G.treeHash(actual.entries)===n.expected_tree);
  ck("node."+n.prefix+".planned_hash",G.treeHash(n.entries)===n.expected_tree);
  ck("node."+n.prefix+".complete_entries_equal",!!actual&&eq(normalize(actual.entries),normalize(n.entries)));
  ck("node."+n.prefix+".unique_names",new Set(actual.entries.map(e=>e.path)).size===actual.entries.length);
  if(n.old_tree)ck("node."+n.prefix+".complete_old_hash",G.treeHash(n.old_entries)===n.old_tree);
  const changedDirect=new Set(p.additions.filter(a=>a.path.startsWith(n.prefix?n.prefix+"/":"")).map(a=>a.path.slice(n.prefix?n.prefix.length+1:0).split("/")[0]));
  for(const before of n.old_entries){
   const after=actual.entries.find(e=>e.path===before.path);
   ck("preserved."+n.prefix+"/"+before.path,!!after&&after.type===before.type&&after.mode===before.mode&&(!changedDirect.has(before.path)?after.sha===before.sha:before.type==="tree"));
  }
  for(const after of actual.entries.filter(e=>!n.old_entries.some(a=>a.path===e.path)))ck("listed_new_child."+n.prefix+"/"+after.path,changedDirect.has(after.path));
 }
 for(const n of x.held_graft.nodes){ck("held_node."+n.prefix,G.treeHash(n.entries)===n.sha);bySha.set(n.sha,n);}
 const resolve=path=>{
  let sha=c.tree,found=null;
  const parts=path.split("/");
  for(let i=0;i<parts.length;i++){const n=bySha.get(sha);if(!n)throw Error("missing complete node for path "+path+" at "+sha);found=n.entries.find(e=>e.path===parts[i]);if(!found)return null;if(i<parts.length-1){if(found.type!=="tree")return null;sha=found.sha;}}
  return found;
 };
 ck("graft.exact_root",resolve(packet.existing_held_graft.path)?.sha===packet.existing_held_graft.tree&&packet.existing_held_graft.tree===x.held_graft.root);
 ck("graft.complete_scope",x.held_graft.nodes.length===7&&x.held_graft.leaves.length===108);
 ck("new_scope.exact158",x.physical_paths.length===158&&new Set(x.physical_paths.map(y=>y.path)).size===158);
 const fullLeaves=[];
 for(const a of p.additions){
  if(a.type==="blob"){const e=resolve(a.path);ck("ordinary_addition."+a.path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===a.sha&&e.size===a.bytes);fullLeaves.push({path:a.path,sha:a.sha});}
  else{ck("exact_existing_graft."+a.path,a.exact_existing_graft===true&&resolve(a.path)?.sha===a.sha);for(const e of x.held_graft.leaves)fullLeaves.push({path:a.path+"/"+e.path,sha:e.sha});}
 }
 ck("ordinary_addition_count",p.additions.filter(a=>a.type==="blob").length===50);
 ck("whole_new_scope_equal",eq(fullLeaves.map(e=>e.path).sort(),x.physical_paths.map(e=>e.path).sort()));
 for(const row of x.physical_paths){const e=resolve(row.path);ck("physical."+row.path+".identity",!!e&&e.type==="blob"&&e.sha===row.git_blob);ck("physical."+row.path+".mode_size",e?.mode==="100644"&&e?.size===row.bytes);}
 ck("packet.complete_body",eq(G.textPin(JSON.stringify(packet,null,2)+"\n"),x.packet.pin));
 const packetMembers=[...packet.ordinary_members,{path:packet.namespace.checkpoint_directory+"/PACKET.json",...x.packet.pin}];
 ck("packet.fifty_entries",packetMembers.length===50&&x.ordinary_members.length===50);
 for(const row of x.ordinary_members){const member=packetMembers.find(e=>e.path===row.path);ck("member."+row.path,!!member&&member.git_blob===row.git_blob&&member.sha256===row.sha256&&member.bytes===row.bytes);}
 const runtime=x.runtime;
 ck("runtime112",runtime.paths.length===112&&runtime.count===112&&runtime.ordinary_count===11&&runtime.opaque_count===101);
 for(const row of runtime.paths){const e=resolve(row.path);ck("runtime."+row.path,!!e&&e.sha===row.git_blob&&e.size===row.bytes&&e.mode==="100644");}
 ck("workflow.exact_body",eq(G.textPin(x.workflow.text),x.workflow.pin));
 ck("workflow.exact_file",resolve(runtime.workflow_path)?.sha===x.workflow.pin.git_blob);
 const sparse=x.workflow.text.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(v=>v.trim().slice(1));
 ck("workflow.complete_sparse",eq(sparse,runtime.paths.map(r=>r.path)));
 ck("output_prefix_absent",resolve(packet.namespace.output_prefix)===null);
 ck("actual626_still_null",packet.new_input_actual626===null&&packet.semantic_admission_performed===false);
 ck("body_access_scope",x.all_original_and_opaque_bodies_unread===true);
 return{schema:"p196.e8.fifth-intake04-held-six-json-diagnostic.canonical-physical-checks.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,counts:{changed_nodes:14,held_graft_nodes:7,ordinary_additions:50,existing_graft_files:108,complete_new_leaves:158,runtime_paths:112},no_overwrite:true,no_deletion:true,no_unlisted_addition:true,opaque_body_reads:0,original_downloads:0,refs:0,runtime:0,actual626:null};
})