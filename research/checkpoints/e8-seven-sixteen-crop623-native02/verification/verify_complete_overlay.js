function verifyLeading716Native02Overlay(p,files,opaqueAliases,grafts,G,H){
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 const sort=xs=>xs.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const checks=[],check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const all=[...files,...opaqueAliases,...grafts],nodes=new Map(p.nodes.map(x=>[x.path,x])),paths=new Set(all.map(x=>x.path));
 const leaf=f=>({mode:f.tree?"040000":"100644",type:f.tree?"tree":"blob",sha:f.tree||f.pin.git_blob});
 check("exact sole-parent detached commit",p.full_commit.sha===p.commit&&p.full_commit.tree.sha===p.tree&&p.full_commit.parents.length===1&&p.full_commit.parents[0].sha===p.parent);
 check("fixed ROOT159 parent",p.parent==="94723a897214b7340c2a12bdad8d52e01f45889a"&&p.parent_tree==="ea5a4b827e1659cb3cd35a31ebcd13b6b65f6ec1"&&p.parent_commit.sha===p.parent&&p.parent_commit.tree.sha===p.parent_tree);
 check("complete unique changed nodes",nodes.size===p.nodes.length&&nodes.has("")&&nodes.get("").sha===p.tree&&nodes.get("").before_sha===p.parent_tree);
 check("complete selected path inventory",paths.size===all.length&&p.selected.length===all.length&&p.ordinary_file_count===files.length&&p.opaque_existing_alias_count===opaqueAliases.length&&p.audited_graft_count===grafts.length);
 check("only one original graft and one source bundle alias",opaqueAliases.length===1&&grafts.length===1&&p.overwrites===0&&p.deletions===0);
 check("all additions or exact reused grafts enumerated",p.added.length+p.reused.length===all.length&&p.reused.every(x=>x.kind==="audited_existing_graft"&&grafts.some(g=>g.path===x.path&&g.tree===x.sha)));
 for(const node of p.nodes){
  const before=sort(clean(node.before_entries)),fresh=sort(clean(node.fresh_complete_metadata.tree));
  check("old complete canonical node "+node.path,node.before_sha===null?before.length===0:G.treeHash(before)===node.before_sha);
  check("fresh complete canonical node "+node.path,node.fresh_complete_metadata.sha===node.sha&&node.fresh_complete_metadata.truncated===false&&G.treeHash(fresh)===node.sha);
  const entries=new Map(before.map(x=>[x.path,x])),prefix=node.path?node.path+"/":"",touched=new Set();
  for(const f of all)if(f.path.startsWith(prefix)){
   const relative=f.path.slice(prefix.length),first=relative.split("/")[0];
   if(touched.has(first))continue;touched.add(first);
   if(!relative.includes("/")){
    const expected={path:first,...leaf(f)},prior=entries.get(first);
    check("additive direct leaf "+f.path,!prior||(!!f.tree&&eq(prior,expected)));
    entries.set(first,expected);
   }else{
    const childPath=prefix+first,child=nodes.get(childPath),prior=entries.get(first);
    check("complete changed child link "+childPath,!!child&&(!prior||prior.type==="tree")&&child?.before_sha===(prior?.sha||null));
    if(child)entries.set(first,{path:first,mode:"040000",type:"tree",sha:child.sha});
   }
  }
  check("whole exact entry set "+node.path,eq(sort([...entries.values()]),fresh)&&eq(fresh,sort(clean(node.expected_entries))));
  for(const e of before)if(!touched.has(e.path))check("unchanged complete entry "+prefix+e.path,eq(e,fresh.find(x=>x.path===e.path)));
 }
 for(const f of all){
  const parts=f.path.split("/"),name=parts.pop(),node=nodes.get(parts.join("/")),actual=node?.fresh_complete_metadata.tree.find(x=>x.path===name),expected=leaf(f);
  check("exact selected leaf "+f.path,actual?.mode===expected.mode&&actual?.type===expected.type&&actual?.sha===expected.sha);
  check("exact selected inventory "+f.path,p.selected.some(x=>x.path===f.path&&x.sha===expected.sha));
  if(f.text!==undefined)check("complete ordinary payload "+f.path,eq(G.textPin(f.text),f.pin));
 }
 for(const f of opaqueAliases)check("opaque alias only retained metadata "+f.path,f.opaque===true&&f.body_read_by_author===false&&f.text===undefined&&!!f.authority&&f.pin.git_blob==="793ff124cec648d57fada3233c03d54f16f7cdc3"&&f.pin.bytes===5384605);
 for(const f of grafts){
  const selected=p.selected.find(x=>x.path===f.path),root=selected?.fresh_root_metadata;
  check("exact393-file original graft",f.tree==="e272e1d7a28b72225b9440d07266b8b5e328c7d5"&&f.files===393&&f.path==="reports/research/EightSevenSixteenCrop623Source02/52240269960"&&f.audit.git_blob==="8842fb83291c468f146d15b43cbe41b854e3e152");
  check("fresh complete graft root metadata",root?.sha===f.tree&&root.truncated===false&&G.treeHash(root.tree)===f.tree);
  check("exact root original-publication authority",f.publication.git_blob==="b1d479954abe7573c3200f8de617f4d4929e82e4"&&selected?.body_reads===0);
 }
 check("no forbidden actions",p.ref_writes===0&&p.original_requests===0&&p.opaque_body_reads===0&&p.local_remote_gets===0&&p.runtime_actions===0);
 return{schema:"p196.e8.leading716-native02.complete-overlay-checks.v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_ADDITIVE_CANONICAL_OVERLAY":"BLOCKED",candidate:p.commit,tree:p.tree,parent:p.parent,parent_tree:p.parent_tree,ordinary_files:files.length,opaque_aliases:opaqueAliases.length,original_grafts:grafts.length,complete_changed_nodes:p.nodes.length,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
