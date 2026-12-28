async function publishNativeAdditiveUnit(config, files, opaqueAliases, grafts, prefix) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")");
 const repo=config.repository||"taco-jpg/p196-algorithm",canon=x=>JSON.stringify(H.canon(x));
 const parent=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+config.parent}));
 if(parent.sha!==config.parent||parent.tree.sha!==config.parent_tree)throw Error("fixed parent mismatch");
 const root={children:new Map()},seen=new Set(),selected=[];
 function insert(path,leaf){
  if(typeof path!=="string"||seen.has(path)||path.startsWith("/")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("unsafe or duplicate selected path");
  seen.add(path);let node=root;const parts=path.split("/");
  for(let i=0;i<parts.length;i++){const name=parts[i],last=i+1===parts.length;
   if(!node.children.has(name))node.children.set(name,last?{leaf}:{children:new Map()});
   const child=node.children.get(name);
   if(last){if(child.leaf!==leaf)throw Error("selected path collision "+path);}
   else{if(child.leaf)throw Error("selected ancestor collision "+path);node=child;}
  }
  selected.push({path,...leaf});
 }
 for(const f of files){
  if(typeof f.text!=="string"||canon(G.textPin(f.text))!==canon(f.pin))throw Error("full ordinary pin "+f.path);
  insert(f.path,{role:f.role,kind:"ordinary",mode:"100644",type:"blob",sha:f.pin.git_blob,pin:f.pin});
 }
 for(const a of opaqueAliases){
  if(a.opaque!==true||a.body_read_by_author!==false||typeof a.text!=="undefined"||!/^[a-f0-9]{40}$/.test(a.pin.git_blob)||!/^[a-f0-9]{64}$/.test(a.pin.sha256)||!Number.isSafeInteger(a.pin.bytes)||a.pin.bytes<=0)throw Error("opaque metadata contract");
  insert(a.path,{role:"actual_source_bundle_alias",kind:"opaque_existing_alias",mode:"100644",type:"blob",sha:a.pin.git_blob,pin:a.pin,origin_path:a.origin_path,authority:a.authority,body_read_by_author:false});
 }
 for(const g of grafts){
  if(!/^[a-f0-9]{40}$/.test(g.tree)||!g.audit||!Number.isSafeInteger(g.files)||g.files<1)throw Error("audited graft contract");
  const fresh=await tr(g.tree,true);
  if(fresh.sha!==g.tree||fresh.truncated===true)throw Error("graft root canonical metadata");
  insert(g.path,{role:g.role,kind:"audited_existing_graft",mode:"040000",type:"tree",sha:g.tree,files:g.files,audit:g.audit,publication:g.publication,fresh_root_metadata:fresh,body_reads:0});
 }
 const clean=rows=>rows.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 const sort=rows=>rows.sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const nodes=[],added=[],reused=[];
 function checkpoint(status,extra={}){store(prefix+"publish_progress",{status,parent:config.parent,parent_tree:config.parent_tree,selected,nodes,added,reused,...extra});}
 checkpoint("BUILDING_COMPLETE_CANONICAL_OVERLAY");
 async function make(node,path,oldSha){
  const old=oldSha?await tr(oldSha,true):null,before=old?clean(old.tree):[],entries=new Map(before.map(x=>[x.path,x]));
  for(const [name,child] of [...node.children].sort((a,b)=>a[0].localeCompare(b[0]))){
   const previous=entries.get(name),fullPath=path?path+"/"+name:name;
   if(child.leaf){
    const v=child.leaf,entry={path:name,mode:v.mode,type:v.type,sha:v.sha};
    if(previous){
     if(v.kind!=="audited_existing_graft"||canon(previous)!==canon(entry))throw Error("overwrite forbidden "+fullPath);
     reused.push({path:fullPath,...v});
    }else{entries.set(name,entry);added.push({path:fullPath,...v});}
   }else{
    if(previous&&previous.type!=="tree")throw Error("non-directory ancestor "+fullPath);
    const sha=await make(child,fullPath,previous?.sha||null);
    entries.set(name,{path:name,mode:"040000",type:"tree",sha});
   }
  }
  const expected=sort([...entries.values()]),predicted=G.treeHash(expected);
  if(predicted===oldSha){return oldSha;}
  checkpoint("TREE_CREATE_PENDING",{pending_tree:{path,sha:predicted,entries:expected}});
  const created=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,tree_elements:expected}));
  if(created.sha!==predicted)throw Error("canonical tree create mismatch "+path);
  checkpoint("TREE_CREATED_READBACK_PENDING",{pending_tree:{path,sha:predicted,entries:expected}});
  const fresh=await tr(predicted,true);
  if(fresh.sha!==predicted||fresh.truncated===true||canon(sort(clean(fresh.tree)))!==canon(expected))throw Error("complete fresh tree entries mismatch "+path);
  nodes.push({path,before_sha:oldSha,before_entries:before,sha:predicted,expected_entries:expected,fresh_complete_metadata:fresh});
  checkpoint("BUILDING_COMPLETE_CANONICAL_OVERLAY");
  return predicted;
 }
 const tree=await make(root,"",config.parent_tree);
 checkpoint("COMMIT_CREATE_PENDING",{tree});
 const created=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:config.parent,tree_sha:tree,message:config.message}));
 checkpoint("COMMIT_CREATED_READBACK_PENDING",{commit:created.sha,tree});
 const full=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+created.sha}));
 if(full.sha!==created.sha||full.tree.sha!==tree||full.parents.length!==1||full.parents[0].sha!==config.parent)throw Error("sole-parent commit readback mismatch");
 const result={schema:"p196.complete-native-additive-detached-publication.v1",commit:created.sha,tree,parent:config.parent,parent_tree:config.parent_tree,parent_commit:parent,full_commit:full,nodes,selected,added,reused,ordinary_file_count:files.length,opaque_existing_alias_count:opaqueAliases.length,audited_graft_count:grafts.length,overwrites:0,deletions:0,ref_writes:0,original_requests:0,opaque_body_reads:0,local_remote_gets:0,runtime_actions:0};
 store(prefix+"publication_subject",result);checkpoint("COMPLETE",{commit:created.sha,tree,node_count:nodes.length});return result;
}

