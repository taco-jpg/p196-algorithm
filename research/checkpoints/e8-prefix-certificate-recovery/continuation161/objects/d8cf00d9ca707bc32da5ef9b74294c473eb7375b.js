function VerifySeventhCollectorWhole(E,B,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(id,ok,detail){if(!ok)throw Error(id);checks.push({check:id,result:"PASS",...(detail===undefined?{}:{detail})});}
 const ns=new Map(E.complete_nodes.map(n=>[n.sha,n])),actual=[];
 ck("candidate_commit",E.commit.sha===E.candidate.commit&&E.commit.tree.sha===E.candidate.tree&&E.commit.parents.length===1&&E.commit.parents[0].sha===E.candidate.sole_parent);
 ck("fixed_ROOT160_parent",E.candidate.sole_parent==="d527cab7d5a259d2805ed09b6b8d0aa059540ed9"&&E.parent_commit.sha===E.candidate.sole_parent&&E.parent_commit.tree.sha===E.candidate.parent_tree&&E.candidate.parent_tree==="937f822862ab84362dec465dbe94636dc751f393");
 for(const n of ns.values()){ck("canonical_full_node:"+n.sha,!n.truncated&&G.treeHash(n.tree)===n.sha);ck("unique_node_names:"+n.sha,new Set(n.tree.map(e=>e.path)).size===n.tree.length);}
 const changed=[];
 function walk(a,b,path){
  if(a===b)return;const A=a?ns.get(a):{tree:[]},Z=ns.get(b);ck("complete_changed_node:"+path,!!A&&!!Z);changed.push({path,before:a,after:b});
  const ma=new Map(A.tree.map(e=>[e.path,e])),mz=new Map(Z.tree.map(e=>[e.path,e]));
  for(const [name,old]of ma){const ne=mz.get(name);ck("no_deletion:"+path+name,!!ne);ck("mode_type_preserved:"+path+name,old.mode===ne.mode&&old.type===ne.type);if(old.type!=="tree")ck("inherited_blob_preserved:"+path+name,old.sha===ne.sha);}
  for(const [name,ne]of mz){const old=ma.get(name);if(old&&old.sha===ne.sha)continue;const p=path+name;if(ne.type==="tree"){ck("directory_mode:"+p,ne.mode==="040000");walk(old?.sha||null,ne.sha,p+"/");}else{ck("new_regular_leaf:"+p,!old&&ne.type==="blob"&&ne.mode==="100644");actual.push({path:p,mode:ne.mode,type:ne.type,git_blob:ne.sha,bytes:ne.size});}}
 }
 walk(E.candidate.parent_tree,E.candidate.tree,"");
 actual.sort((a,b)=>a.path.localeCompare(b.path));changed.sort((a,b)=>a.path.localeCompare(b.path));
 ck("all_43_expected_additions",actual.length===43&&E.expected.length===43&&eq(actual,E.expected.map(e=>({path:e.path,mode:e.mode,type:e.type,git_blob:e.pin.git_blob,bytes:e.pin.bytes})).sort((a,b)=>a.path.localeCompare(b.path))));
 ck("all_14_changed_nodes",changed.length===14&&eq(changed,E.diff.pairs));
 ck("exact_saved_diff",eq(actual,E.diff.leaves)&&E.diff.overwrites===0&&E.diff.deletions===0);
 for(const e of E.expected){const s=B[e.pin.git_blob];ck("full_payload_identity:"+e.role,typeof s==="string"&&eq(G.textPin(s),e.pin));}
 const packet=JSON.parse(B[E.packet.git_blob]),C=JSON.parse(B[E.configuration.git_blob]);
 ck("packet_full_body",eq(G.textPin(B[E.packet.git_blob]),E.packet));
 ck("packet_inventory_self_qualification",packet.candidate_additions_exclude_packet_itself&&packet.candidate_file_count===43&&packet.candidate_additions.length===42);
 ck("packet_all_inventory_matches",eq(packet.candidate_additions,E.expected.filter(e=>e.role!=="packet")));
 ck("workflow_and_publisher_selected",E.runtime_bindings.length===2&&E.runtime_bindings.some(e=>e.path===C.publisher_path&&e.git_blob===packet.controls.publisher.git_blob)&&E.runtime_bindings.some(e=>e.path===C.workflow_path&&e.git_blob===packet.controls.workflow.git_blob));
 for(const r of E.runtime_bindings){const e=actual.find(x=>x.path===r.path);ck("runtime_path_exact:"+r.path,!!e&&e.git_blob===r.git_blob&&e.bytes===r.bytes&&e.mode===r.mode);}
 ck("no_ref_created",packet.first_ref===null);ck("actual_source_freeze_pending",packet.actual_source_freeze===null&&packet.actual_source_admission===null&&packet.native_result===null);
 return{schema:"p196.e8.seventh-carry625-source01-first-collector-whole-checks.v1",status:"PASS_FRESH_COMPLETE_ADDITIVE_CANONICAL_TREE",candidate:E.candidate,checks,check_count:checks.length,failed:0,additions:43,changed_nodes:14,overwrites:0,deletions:0,runtime_checkout_leaves:1,workflow_binding:1,ref_writes:0};
}
