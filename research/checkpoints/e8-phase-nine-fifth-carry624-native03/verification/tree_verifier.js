function verifyFifth03CompleteOverlay(p,files,opaqueAliases){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource"));
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 const sort=xs=>xs.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const all=files.concat(opaqueAliases),nodes=new Map(p.nodes.map(x=>[x.path,x])),paths=new Set(all.map(x=>x.path));
 check("exact sole parent",p.full_commit.sha===p.commit&&p.full_commit.tree.sha===p.tree&&p.full_commit.parents.length===1&&p.full_commit.parents[0].sha===p.parent);
 check("fixed parent complete identity",p.parent_commit.sha===p.parent&&p.parent_commit.tree.sha===p.parent_tree);
 check("unique complete changed nodes",nodes.size===p.nodes.length&&nodes.has(""));
 check("exact root node binding",nodes.get("")?.sha===p.tree&&nodes.get("")?.before_sha===p.parent_tree);
 check("exact ordinary and opaque-alias additions",paths.size===all.length&&p.ordinary_file_count===files.length&&p.opaque_existing_alias_count===opaqueAliases.length&&p.added.length===all.length&&p.selected.length===all.length);
 check("no overwrite deletion or unlisted special graft",p.overwrites===0&&p.deletions===0&&p.opaque_existing_alias_count===1&&p.audited_graft_count===0&&p.reused.length===0);
 for(const node of p.nodes){
  const before=sort(clean(node.before_entries)),fresh=sort(clean(node.fresh_complete_metadata.tree));
  check("old complete canonical node "+node.path,node.before_sha===null?before.length===0:G.treeHash(before)===node.before_sha);
  check("fresh complete canonical node "+node.path,node.fresh_complete_metadata.sha===node.sha&&node.fresh_complete_metadata.truncated===false&&G.treeHash(fresh)===node.sha);
  const map=new Map(before.map(x=>[x.path,x])),prefix=node.path?node.path+"/":"",touched=new Set();
  for(const f of all)if(f.path.startsWith(prefix)){
   const relative=f.path.slice(prefix.length),first=relative.split("/")[0];
   if(touched.has(first))continue;touched.add(first);
   if(!relative.includes("/")){
    check("fresh direct leaf absent before "+f.path,!map.has(first));
    map.set(first,{path:first,mode:"100644",type:"blob",sha:f.pin.git_blob});
   }else{
    const childPath=prefix+first,child=nodes.get(childPath),prior=map.get(first);
    check("complete selected directory link "+childPath,!!child&&(!prior||prior.type==="tree")&&child?.before_sha===(prior?.sha||null));
    if(child)map.set(first,{path:first,mode:"040000",type:"tree",sha:child.sha});
   }
  }
  check("whole expected entry set "+node.path,eq(sort([...map.values()]),fresh)&&eq(fresh,sort(clean(node.expected_entries))));
  for(const e of before)if(!touched.has(e.path))check("unchanged immediate entry "+prefix+e.path,eq(e,fresh.find(x=>x.path===e.path)));
 }
 for(const f of files){
  const parts=f.path.split("/"),name=parts.pop(),node=nodes.get(parts.join("/")),leaf=node?.fresh_complete_metadata.tree.find(x=>x.path===name);
  check("full ordinary payload "+f.path,eq(G.textPin(f.text),f.pin));
  check("exact candidate leaf "+f.path,leaf?.mode==="100644"&&leaf?.type==="blob"&&leaf?.sha===f.pin.git_blob);
  check("selected and added leaf inventory "+f.path,p.selected.some(x=>x.path===f.path&&x.sha===f.pin.git_blob)&&p.added.some(x=>x.path===f.path&&x.sha===f.pin.git_blob));
 }
 for(const f of opaqueAliases){
  const parts=f.path.split("/"),name=parts.pop(),node=nodes.get(parts.join("/")),leaf=node?.fresh_complete_metadata.tree.find(x=>x.path===name);
  check("exact existing opaque alias "+f.path,leaf?.mode==="100644"&&leaf?.type==="blob"&&leaf?.sha===f.pin.git_blob&&f.body_read_by_author===false&&f.opaque===true&&typeof f.text==="undefined"&&!!f.authority);
  check("opaque alias exact declared addition "+f.path,p.selected.some(x=>x.path===f.path&&x.sha===f.pin.git_blob)&&p.added.some(x=>x.path===f.path&&x.sha===f.pin.git_blob));
 }
 check("no external activation or protected acquisition",p.ref_writes===0&&p.original_requests===0&&p.opaque_body_reads===0&&p.local_remote_gets===0&&p.runtime_actions===0);
 return{schema:"p196.e8.fifth-native03.complete-additive-overlay-checks.v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_CANONICAL_OVERLAY":"BLOCKED",candidate:p.commit,tree:p.tree,parent:p.parent,parent_tree:p.parent_tree,ordinary_additions:files.length,opaque_existing_aliases:opaqueAliases.length,complete_changed_nodes:p.nodes.length,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
