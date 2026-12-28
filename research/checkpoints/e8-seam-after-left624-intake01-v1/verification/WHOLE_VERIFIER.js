function verifySeamWhole(I,H,G){
  const checks=[],put=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),canon=x=>JSON.stringify(H.canon(x)),eq=(id,a,b)=>put(id,canon(a)===canon(b));
  const additions=new Map(I.additions.map(a=>[a.path,a]));
  put("scope.unique_addition_paths",additions.size===I.additions.length);
  put("scope.ordinary_only",I.additions.every(a=>a.type==="blob"&&a.mode==="100644"&&/^[0-9a-f]{40}$/.test(a.git_blob)));
  const parents=new Map(I.parent_trees.map(t=>[t.sha,t])),fresh=new Map(I.candidate_trees.map(t=>[t.sha,t]));
  for(const [kind,trees]of [["parent",parents],["candidate",fresh]])for(const [sha,t]of trees){
    put(kind+"."+sha+".complete",t.truncated===false);
    eq(kind+"."+sha+".sha",t.sha,sha);
    eq(kind+"."+sha+".canonical_hash",G.treeHash(t.tree),sha);
    put(kind+"."+sha+".unique_names",new Set(t.tree.map(x=>x.path)).size===t.tree.length);
  }
  const p=I.parent_commit_record,c=I.candidate_commit_record;
  eq("parent.commit",p.sha,I.fixed_parent.commit);eq("parent.tree",p.tree.sha,I.fixed_parent.tree);
  eq("candidate.commit",c.sha,I.candidate.commit);eq("candidate.tree",c.tree.sha,I.candidate.tree);
  eq("candidate.sole_parent",c.parents.map(x=>x.sha),[I.fixed_parent.commit]);
  const seen=new Set(),visited=new Set(),hasPrefix=x=>[...additions.keys()].some(y=>y.startsWith(x+"/"));
  function compare(oldSha,newSha,prefix){
    const old=oldSha?parents.get(oldSha):null,cur=fresh.get(newSha);
    put("node."+prefix+".fresh_present",!!cur);
    put("node."+prefix+".old_present",oldSha===null||!!old);
    if(!cur||(oldSha&&!old))return;
    visited.add(newSha);
    const om=new Map((old?old.tree:[]).map(x=>[x.path,x])),nm=new Map(cur.tree.map(x=>[x.path,x]));
    for(const [name,e]of om){
      const n=nm.get(name),path=prefix?prefix+"/"+name:name;
      put("preserve."+path+".present",!!n);
      if(!n)continue;
      eq("preserve."+path+".mode",n.mode,e.mode);eq("preserve."+path+".type",n.type,e.type);
      if(n.sha!==e.sha){
        put("changed."+path+".only_declared_directory",e.type==="tree"&&hasPrefix(path));
        if(e.type==="tree"&&n.type==="tree")compare(e.sha,n.sha,path);
      }else put("preserve."+path+".identity",true);
    }
    for(const [name,e]of nm)if(!om.has(name)){
      const path=prefix?prefix+"/"+name:name;
      if(e.type==="tree"){
        put("new_directory."+path+".required",hasPrefix(path));
        compare(null,e.sha,path);
      }else{
        const a=additions.get(path);
        put("addition."+path+".declared",!!a);
        if(a){eq("addition."+path+".entry",{mode:e.mode,type:e.type,sha:e.sha},{mode:a.mode,type:a.type,sha:a.git_blob});
          if(e.size!==undefined)eq("addition."+path+".size",e.size,a.bytes);seen.add(path);}
      }
    }
  }
  compare(I.fixed_parent.tree,I.candidate.tree,"");
  eq("scope.complete_exact_additions",[...seen].sort(),[...additions.keys()].sort());
  eq("scope.exact_fresh_nodes",[...visited].sort(),[...fresh.keys()].sort());
  const all=new Map([...parents,...fresh]);
  function resolve(path){
    const parts=path.split("/");let sha=I.candidate.tree,e=null;
    for(let i=0;i<parts.length;i++){const t=all.get(sha);if(!t)return null;e=t.tree.find(x=>x.path===parts[i]);if(!e)return null;if(i+1<parts.length&&e.type!=="tree")return null;sha=e.sha;}
    return e;
  }
  const runtime=new Map(I.runtime_entries.map(x=>[x.path,x]));
  eq("runtime.path_set",I.runtime_paths.slice().sort(),[...runtime.keys()].sort());
  for(const path of I.runtime_paths){const e=resolve(path),x=runtime.get(path);put("runtime."+path+".resolves",!!e);
    if(e&&x)eq("runtime."+path+".entry",{mode:e.mode,type:e.type,sha:e.sha},{mode:x.mode,type:x.type,sha:x.git_blob});}
  const graft=resolve(I.original_graft.path);
  put("original_graft.resolves",!!graft);
  if(graft)eq("original_graft.exact",{mode:graft.mode,type:graft.type,sha:graft.sha},{mode:"040000",type:"tree",sha:I.original_graft.tree});
  eq("actions.original_acquisitions",I.actions.original_acquisitions,0);
  eq("actions.opaque_reads",I.actions.opaque_reads,0);
  eq("actions.local_source_gets",I.actions.local_source_gets,0);
  eq("actions.runtime_invocations",I.actions.runtime_invocations,0);
  eq("actions.ref_writes",I.actions.ref_writes,0);
  return{schema:"p196.e8-seam-after-left624-intake01-whole-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,added_paths:seen.size,fresh_nodes:visited.size,runtime_paths:I.runtime_paths.length,checks};
}
