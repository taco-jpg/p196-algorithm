async function independentlyBindLeftMetadataWhole(B,tr,H,G){
 const checks=[],freshNodes={},usedHistorical=new Set(),modified=[],bindings=[],canon=x=>JSON.stringify(H.canon(x));
 function eq(id,a,b){const ok=canon(a)===canon(b);checks.push({id,pass:ok,...(ok?{}:{actual:a,expected:b})});}
 function ck(id,b){checks.push({id,pass:!!b});}
 const norm=tree=>tree.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 async function node(sha,fresh=false){
  if(freshNodes[sha])return freshNodes[sha];
  if(!fresh&&B.prior.snapshots[sha]){if(!usedHistorical.has(sha)){usedHistorical.add(sha);eq("inherited.canonical."+sha,G.treeHash(B.prior.snapshots[sha].tree),sha);ck("inherited.untruncated."+sha,B.prior.snapshots[sha].truncated===false);}return B.prior.snapshots[sha];}
  const n=await tr(sha,true);eq("fresh.canonical."+sha,G.treeHash(n.tree),sha);ck("fresh.untruncated."+sha,n.truncated===false);freshNodes[sha]=n;return n;
 }
 eq("commit.current",B.commit.sha,"2093e07559f80db3b7090d4e6d1e397b2f598743");
 eq("commit.tree",B.commit.tree.sha,"86c59163b47066503b3b351f1af09fd37c306bde");
 eq("commit.sole_parent",B.commit.parents.map(x=>x.sha),["48ab9fb80893cd9a43fb52e6bcc1124c132af48d"]);
 eq("parent.tree",B.parent_commit.tree.sha,"1ca9183b4a749b7e8e7fa4f553798085e8757d5a");
 eq("parent.root149",B.parent_commit.parents.map(x=>x.sha),["140372f457960cd2412348b3154efc1cf9595280"]);
 const p=B.packet,cp=p.checkpoint;
 const paths=[
 ["CONTROL_API.json",B.api_pin],["STATIC_CHECKS.json",B.static_pin],["VERIFY_INPUTS.json",B.input_pin],
 ["VERIFY.mjs",B.verifier_pin],["METADATA_CORRECTION.json",B.correction_pin],
 ["HISTORICAL_HEADER_REJECTION.json",B.rejection_pin],["REVIEWER_OBSTRUCTION.json",B.obstruction_pin],
 ["SOURCE_PACKET.json",B.packet_pin]
 ].map(([name,pin])=>({path:cp+"/"+name,mode:"100644",type:"blob",sha:pin.git_blob,bytes:pin.bytes}));
 eq("overlay.exact_count",paths.length,8);eq("overlay.only_metadata_directory",cp,"research/checkpoints/e8-left-after-crop623-intake01-v1/metadata02");
 async function walk(path,oldSha,newSha,edits){
  const before=oldSha?await node(oldSha):{tree:[]},after=await node(newSha,true);
  const oldMap=new Map(before.tree.map(e=>[e.path,e])),newMap=new Map(after.tree.map(e=>[e.path,e])),want=new Map(oldMap),groups=new Map();
  for(const e of edits){const name=(path?e.path.slice(path.length+1):e.path).split("/")[0];if(!groups.has(name))groups.set(name,[]);groups.get(name).push(e);}
  for(const[name,es]of groups){const full=path?path+"/"+name:name;const leaf=es.find(e=>e.path===full);
   if(leaf){eq("overlay.unique_leaf."+full,es.length,1);ck("overlay.no_overwrite."+full,!oldMap.has(name));eq("overlay.exact_leaf."+full,newMap.get(name)&&[newMap.get(name).mode,newMap.get(name).type,newMap.get(name).sha,newMap.get(name).size],["100644","blob",leaf.sha,leaf.bytes]);want.set(name,{path:name,mode:"100644",type:"blob",sha:leaf.sha});}
   else{const o=oldMap.get(name),n=newMap.get(name);ck("overlay.directory."+full,(!o||o.type==="tree")&&n?.type==="tree");if(!n)throw Error("Missing directory "+full);await walk(full,o?.sha,n.sha,es);want.set(name,{path:name,mode:"040000",type:"tree",sha:n.sha});}
  }
  const expected=norm([...want.values()]);eq("overlay.complete_entry_set."+path,norm(after.tree),expected);eq("overlay.independent_canonical_hash."+path,G.treeHash(expected),newSha);
  modified.push({path,old_tree:oldSha||null,new_tree:newSha,entries:after.tree.length});
 }
 await walk("",B.parent_commit.tree.sha,B.commit.tree.sha,paths);
 eq("overlay.modified_nodes",modified.length,5);
 eq("overlay.author_complete_nodes",modified.map(x=>[x.path,x.new_tree]).sort(),B.author_whole.complete_fresh_nodes.map(x=>[x.path,x.sha]).sort());
 for(const a of B.author_whole.complete_fresh_nodes)eq("overlay.author_full_immediate_entries."+a.path,norm(a.tree),norm(freshNodes[a.sha].tree));
 const canonicalEdits=paths.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 eq("overlay.exact_prediction",B.author_whole.prediction.edits.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),canonicalEdits);
 async function locate(root,path){let sha=root;const parts=path.split("/"),chain=[];for(let i=0;i<parts.length;i++){const n=await node(sha);const e=n.tree.find(e=>e.path===parts[i]);if(!e)throw Error("Missing leaf "+path);chain.push({tree:sha,path:parts.slice(0,i).join("/")});if(i===parts.length-1)return{entry:e,chain};if(e.type!=="tree")throw Error("Non-directory "+path);sha=e.sha;}}
 for(const m of p.members){const b=await locate(B.commit.tree.sha,m.path);eq("selected.current_member."+m.role,[b.entry.mode,b.entry.type,b.entry.sha,b.entry.size],["100644","blob",m.pin.git_blob,m.pin.bytes]);bindings.push({kind:"current_packet_member",path:m.path,entry:b.entry});}
 for(const path of B.checkout.paths){const before=await locate(B.parent_commit.tree.sha,path),after=await locate(B.commit.tree.sha,path),r=B.checkout.bindings[path],expected=r.pin||{git_blob:r.git_blob,bytes:r.bytes};
  eq("runtime.unchanged."+path,before.entry,after.entry);eq("runtime.current_exact."+path,[after.entry.mode,after.entry.type,after.entry.sha,after.entry.size],["100644","blob",expected.git_blob,expected.bytes]);bindings.push({kind:"runtime",path,entry:after.entry,unchanged:true,opaque_body_read:false});
 }
 eq("runtime.complete_count",B.checkout.paths.length,119);
 const graft=p.complete_original.graft,before=await locate(B.parent_commit.tree.sha,graft.path),after=await locate(B.commit.tree.sha,graft.path);
 eq("original.graft_unchanged",before.entry,after.entry);eq("original.graft_exact",[after.entry.type,after.entry.sha],["tree","c8b298bc2e5e8cf3e43de7a5977ca6d93667761a"]);
 eq("original.file_count",p.complete_original.files,1981);
 eq("original.root_complete_audit_reused",p.complete_original.ordered_whole_parts_manifest.git_blob,"2c8302091f7515dec89953663d2d7dc8c30561e1");
 eq("author.no_runtime_change",B.author_whole.runtime_changes,0);
 return{schema:"p196.left-crop623-metadata02-independent-whole-tree-v1",subject:{commit:B.commit.sha,tree:B.commit.tree.sha,parent:B.parent_commit.sha,parent_tree:B.parent_commit.tree.sha},commit_metadata:B.commit,original_commit_metadata:B.parent_commit,changes:paths,modified_nodes:modified,fresh_complete_nodes:freshNodes,reused_complete_nodes:[...usedHistorical],prior_full_whole:B.prior_pin,bindings,ordinary_additions:8,overwrites:0,deletions:0,unlisted_changes:0,runtime_checkout_count:119,original_graft:{path:graft.path,tree:graft.sha,files:1981},checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),opaque_body_reads:0,original_requests:0,ref_mutations:0};
}