function verifySeventhCompleteOverlay(p,files,opaque,grafts,runtime,checkout,G,H){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha})),sort=xs=>xs.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const selected=[...files.map(f=>({path:f.path,mode:"100644",type:"blob",sha:f.pin.git_blob,kind:"ordinary"})),...opaque.map(f=>({path:f.path,mode:"100644",type:"blob",sha:f.pin.git_blob,kind:"opaque_existing_alias"})),...grafts.map(g=>({path:g.path,mode:"040000",type:"tree",sha:g.tree,kind:"audited_existing_graft"}))],nodes=new Map(p.nodes.map(x=>[x.path,x]));
 ck("exact candidate sole fixed parent",p.full_commit.sha===p.commit&&p.full_commit.tree.sha===p.tree&&p.full_commit.parents.length===1&&p.full_commit.parents[0].sha===p.parent&&p.parent==="d527cab7d5a259d2805ed09b6b8d0aa059540ed9",p.full_commit);
 ck("fixed parent tree identity",p.parent_commit.sha===p.parent&&p.parent_commit.tree.sha===p.parent_tree&&p.parent_tree==="937f822862ab84362dec465dbe94636dc751f393",{parent:p.parent,parent_tree:p.parent_tree});
 ck("unique complete changed directories",nodes.size===p.nodes.length&&nodes.has("")&&nodes.get("").sha===p.tree&&nodes.get("").before_sha===p.parent_tree,{count:nodes.size});
 ck("complete selected path inventory",new Set(selected.map(x=>x.path)).size===selected.length&&eq(sort(clean(selected)),sort(clean(p.selected)))&&p.ordinary_file_count===files.length&&p.opaque_existing_alias_count===opaque.length&&p.audited_graft_count===grafts.length,{ordinary:files.length,opaque:opaque.length,grafts:grafts.length});
 ck("no overwrite delete or historical graft reuse",p.overwrites===0&&p.deletions===0&&p.reused.length===0&&p.added.length===selected.length,{added:p.added.length,reused:p.reused.length});
 for(const node of p.nodes){
  const before=sort(clean(node.before_entries)),fresh=sort(clean(node.fresh_complete_metadata.tree)),map=new Map(before.map(x=>[x.path,x])),prefix=node.path?node.path+"/":"",touched=new Set();
  ck("full prior node canonical "+node.path,node.before_sha===null?before.length===0:G.treeHash(before)===node.before_sha,{sha:node.before_sha});
  ck("full fresh node canonical "+node.path,node.fresh_complete_metadata.sha===node.sha&&node.fresh_complete_metadata.truncated===false&&G.treeHash(fresh)===node.sha,{sha:node.sha});
  for(const f of selected)if(f.path.startsWith(prefix)){
   const relative=f.path.slice(prefix.length),first=relative.split("/")[0];if(touched.has(first))continue;touched.add(first);
   if(!relative.includes("/")){ck("fresh selected leaf absent before "+f.path,!map.has(first),{kind:f.kind});map.set(first,{path:first,mode:f.mode,type:f.type,sha:f.sha});}
   else{const childPath=prefix+first,child=nodes.get(childPath),previous=map.get(first);ck("selected directory canonical link "+childPath,!!child&&(!previous||previous.type==="tree")&&child.before_sha===(previous?.sha||null),{child:child?.sha});if(child)map.set(first,{path:first,mode:"040000",type:"tree",sha:child.sha});}
  }
  ck("complete expected immediate entries "+node.path,eq(sort([...map.values()]),fresh)&&eq(fresh,sort(clean(node.expected_entries))),{entries:fresh.length});
  for(const e of before)if(!touched.has(e.path))ck("unselected entry unchanged "+prefix+e.path,eq(e,fresh.find(x=>x.path===e.path)),{sha:e.sha});
 }
 for(const f of selected){const z=f.path.split("/"),name=z.pop(),n=nodes.get(z.join("/")),leaf=n?.fresh_complete_metadata.tree.find(x=>x.path===name);ck("exact selected candidate entry "+f.path,leaf?.sha===f.sha&&leaf?.type===f.type&&leaf?.mode===f.mode,{sha:f.sha,kind:f.kind});ck("exact added inventory "+f.path,p.added.some(x=>x.path===f.path&&x.sha===f.sha&&x.kind===f.kind),{sha:f.sha});}
 for(const f of files)ck("full ordinary candidate bytes "+f.path,eq(G.textPin(f.text),f.pin),f.pin);
 for(const q of opaque){const x=p.added.find(e=>e.path===q.path);ck("opaque alias metadata only "+q.path,q.opaque===true&&q.body_read_by_author===false&&x.body_read_by_author===false&&eq(q.pin,x.pin)&&q.origin_path===x.origin_path,{pin:q.pin,origin_path:q.origin_path,body_read:false});}
 for(const g of grafts){const x=p.added.find(e=>e.path===g.path);ck("exact audited original graft "+g.path,x.sha===g.tree&&x.files===374&&eq(x.audit,g.audit)&&x.body_reads===0&&x.fresh_root_metadata.truncated===false&&G.treeHash(x.fresh_root_metadata.tree)===g.tree,{tree:g.tree,files:g.files,audit:g.audit});}
 ck("full checkout resolved from actual candidate",checkout.root===p.tree&&Object.keys(checkout.leaves).length===runtime.entries.length&&runtime.entries.length===107,{leaves:runtime.entries.length});
 for(const[path,node]of Object.entries(checkout.nodes))ck("actual checkout canonical node "+path,node.complete_metadata.sha===node.sha&&node.complete_metadata.truncated===false&&G.treeHash(node.complete_metadata.tree)===node.sha,{sha:node.sha,entries:node.complete_metadata.tree.length});
 for(const e of runtime.entries){const l=checkout.leaves[e.path];ck("actual candidate checkout consumer "+e.path,l?.sha===e.pin.git_blob&&l?.size===e.pin.bytes&&l?.mode==="100644"&&l?.type==="blob",{sha:e.pin.git_blob,bytes:e.pin.bytes});}
 ck("no activation or protected acquisition",p.ref_writes===0&&p.original_requests===0&&p.opaque_body_reads===0&&p.local_remote_gets===0&&p.runtime_actions===0,{ref:0,originals:0,opaque:0,LOCAL:0,runtime:0});
 return{schema:"p196.e8.seventh-carry625-native01.complete-whole-candidate.v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_CANONICAL_CANDIDATE_AND_ALL_CHECKOUT_CONSUMERS":"BLOCKED",candidate:p.commit,tree:p.tree,parent:p.parent,parent_tree:p.parent_tree,ordinary_additions:files.length,opaque_existing_aliases:opaque.length,exact_original_grafts:grafts.length,original_graft_files:374,complete_changed_nodes:p.nodes.length,runtime_consumers:107,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,complete_publication:p,complete_checkout:checkout};
}
