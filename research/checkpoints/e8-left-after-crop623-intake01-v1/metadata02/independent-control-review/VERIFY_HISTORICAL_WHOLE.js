async function independentlyBindLeftWhole(B,tr,H,G) {
 const checks=[],snapshots={},bindings=[],canon=x=>JSON.stringify(H.canon(x));
 function eq(id,a,b){const ok=canon(a)===canon(b);checks.push({id,pass:ok,...(ok?{}:{actual:a,expected:b})});}
 function ok(id,x,detail){checks.push({id,pass:!!x,...(x?{}:{detail})});}
 const entries=t=>t.tree.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 async function fresh(sha){if(!snapshots[sha]){snapshots[sha]=await tr(sha,true);eq("canonical."+sha,G.treeHash(snapshots[sha].tree),sha);ok("complete."+sha,snapshots[sha].truncated===false);}return snapshots[sha];}
 const packet=B.packet,ordinary=[...packet.members.map(x=>({path:x.path,pin:{git_blob:x.git_blob||x.pin?.git_blob,sha256:x.sha256||x.pin?.sha256,bytes:x.bytes||x.pin?.bytes}})),{path:packet.checkpoint+"/SOURCE_PACKET.json",pin:B.packet_pin}];
 const changes=ordinary.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob,bytes:x.pin.bytes}));
 changes.push({path:packet.complete_original.graft.path,mode:"040000",type:"tree",sha:packet.complete_original.graft.sha});
 eq("overlay.ordinary_count",ordinary.length,72);
 eq("overlay.unique_paths",new Set(changes.map(x=>x.path)).size,changes.length);
 const modifiedNodes=[];
 async function walkDelta(path,oldSha,newSha,mods){
   const n=await fresh(newSha),o=oldSha?await fresh(oldSha):{tree:[]};
   const oldMap=new Map(o.tree.map(x=>[x.path,x])),newMap=new Map(n.tree.map(x=>[x.path,x])),expected=new Map(oldMap);
   const groups=new Map();for(const m of mods){const rel=path?m.path.slice(path.length+1):m.path;const h=rel.split("/")[0];if(!groups.has(h))groups.set(h,[]);groups.get(h).push(m);}
   for(const [name,group]of groups){
     const full=path?path+"/"+name:name,leaf=group.find(x=>x.path===full);
     if(leaf){eq("overlay.leaf_unambiguous."+full,group.length,1);ok("overlay.no_overwrite."+full,!oldMap.has(name));expected.set(name,{path:name,mode:leaf.mode,type:leaf.type,sha:leaf.sha});const actual=newMap.get(name);eq("overlay.selected_leaf."+full,actual&&{path:actual.path,mode:actual.mode,type:actual.type,sha:actual.sha},{path:name,mode:leaf.mode,type:leaf.type,sha:leaf.sha});if(leaf.type==="blob")eq("overlay.selected_bytes."+full,actual?.size,leaf.bytes);}
     else {const old=oldMap.get(name),now=newMap.get(name);ok("overlay.directory."+full,(!old||old.type==="tree")&&now?.type==="tree");if(!now)continue;await walkDelta(full,old?.sha,now.sha,group);expected.set(name,{path:name,mode:"040000",type:"tree",sha:now.sha});}
   }
   const want=[...expected.values()].map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
   eq("overlay.full_entries."+path,entries(n),want);eq("overlay.canonical_prediction."+path,G.treeHash(want),newSha);
   modifiedNodes.push({path,old_tree:oldSha||null,new_tree:newSha,entry_count:n.tree.length});
 }
 await walkDelta("",B.parent_tree,B.tree,changes);
 eq("overlay.changed_nodes",modifiedNodes.length,18);
 eq("overlay.author_node_set",modifiedNodes.map(x=>[x.path,x.new_tree]).sort(),B.author_whole.fresh_complete_nodes.map(x=>[x.path,x.sha]).sort());
 async function locate(tree,path,label){
   let sha=tree;const parts=path.split("/"),chain=[];
   for(let i=0;i<parts.length;i++){const node=await fresh(sha),e=node.tree.find(x=>x.path===parts[i]);chain.push({path:parts.slice(0,i).join("/"),tree:sha});if(!e)throw Error("Missing "+label+" "+path);if(i===parts.length-1)return {entry:e,tree_chain:chain};if(e.type!=="tree")throw Error("Non-directory "+path);sha=e.sha;}
 }
 for(const row of ordinary){const b=await locate(B.tree,row.path,"ordinary");eq("ordinary.leaf."+row.path,[b.entry.type,b.entry.mode,b.entry.sha,b.entry.size],["blob","100644",row.pin.git_blob,row.pin.bytes]);bindings.push({path:row.path,pin:row.pin,...b});}
 const checkout=B.checkout;
 for(const path of checkout.paths){
   const observed=await locate(B.tree,path,"runtime"),r=checkout.bindings[path],pin=r.pin||{git_blob:r.git_blob,bytes:r.bytes};
   eq("runtime.entry."+path,[observed.entry.type,observed.entry.mode,observed.entry.sha,observed.entry.size],["blob","100644",pin.git_blob,pin.bytes]);
   const expected=B.author_whole.runtime_checkout_bindings.find(x=>x.path===path);
   eq("runtime.author_fresh_entry."+path,observed,expected&&{entry:expected.entry,tree_chain:expected.tree_chain});
   if(r.kind==="INHERITED_FIXED_PARENT_LEAF"){const old=await locate(B.parent_tree,path,"inherited");eq("runtime.inherited_identity."+path,[old.entry.type,old.entry.mode,old.entry.sha,old.entry.size],[observed.entry.type,observed.entry.mode,observed.entry.sha,observed.entry.size]);eq("runtime.current_parent_chain."+path,old.tree_chain,r.tree_chain);}
   bindings.push({kind:"runtime",path,...observed,opaque_body_read:false});
 }
 const graft=await locate(B.tree,packet.complete_original.graft.path,"original graft");
 eq("original.exact_graft",[graft.entry.type,graft.entry.sha],["tree",packet.complete_original.graft.sha]);
 eq("original.root_whole_pin",packet.complete_original.ordered_whole_parts_manifest.git_blob,"2c8302091f7515dec89953663d2d7dc8c30561e1");
 eq("original.file_count",packet.complete_original.files,1981);
 const baselineDir="research/ci/e8_four_edge_after_crop623_intake01_v1";
 const baselineBindings=[
   [baselineDir+"/hosted_prefix_intake.py","3e6220993fb67bd9af2a396f2a8e2dbb5f01fe4a",56247],
   [baselineDir+"/plan.json","fab7f45268ab79c439f19399a00c082ba2d6802e",8079],
   [".github/workflows/research-e8-four-edge-after-crop623-intake01.yml","9c895d09b8a576a950d77af8559886b5f2177bb1",29475],
   [baselineDir+"/reassemble_four_edge_original.py","474eb618ca6fcfa3873c750e05018e0cb58cf95e",10305],
   [baselineDir+"/actual_result/source_pins.json","a47eeae2126e2be904e7624580a38003ae386416",3678],
   [baselineDir+"/intake_after_scalar_moving622_reuse.py","df79cd16ec1e326832c9e4a311bfd2c4f0b54cce",89911],
   [baselineDir+"/intake_after_scalar_moving622_c458_history.py","c45838dcea434ff52728e78acfd5a5039999550d",78898],
   [baselineDir+"/restore_crop623.py","48add92f70cab692fe1da801a2eaf7677b4e9805",15491],
   [baselineDir+"/intake_delta_content_transport_after622_v1.py","6c2687255db826d7738b0284360124805c1c6b29",15491]
 ];
 for(const [path,sha,bytes]of baselineBindings){const e=await locate(B.baseline_tree,path,"executed baseline");eq("baseline.actual_deployed."+path,[e.entry.type,e.entry.mode,e.entry.sha,e.entry.size],["blob","100644",sha,bytes]);bindings.push({kind:"executed_baseline",path,...e});}
 return {schema:"p196.left-on-crop623-independent-whole-tree-checks-v1",candidate:{commit:B.commit,tree:B.tree,parent:B.parent,parent_tree:B.parent_tree},ordinary_additions:ordinary.length,original_graft:{path:packet.complete_original.graft.path,tree:packet.complete_original.graft.sha,files:1981,body_audit_reused:true},modified_nodes:modifiedNodes,snapshots,bindings,checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),original_requests:0,opaque_body_reads:0,ref_actions:0};
}
