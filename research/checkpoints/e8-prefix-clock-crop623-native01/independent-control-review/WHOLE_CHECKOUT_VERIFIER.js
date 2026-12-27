async function auditPrefixClockCandidate(input, tr, H, G) {
  const checks=[], nodes={}, pathNodes={}, seen=new Map(), additions=[], changedPaths=[];
  const check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const normalEntry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
  const get=sha=>{
    if(!seen.has(sha))seen.set(sha,(async()=>{const x=await tr(sha,true);nodes[sha]=x;return x;})());
    return seen.get(sha);
  };
  const commit=input.commit, packet=input.packet.json, cp=packet.subject.cp, graft=packet.original_source_custody;
  check("commit.candidate_identity",commit.sha===input.candidate&&commit.tree.sha===input.tree&&commit.parents.length===1&&commit.parents[0].sha===input.parent,{commit:commit.sha,tree:commit.tree.sha,parents:commit.parents.map(x=>x.sha)});
  check("commit.parent_tree",input.parentCommit.sha===input.parent&&input.parentCommit.tree.sha===input.parentTree);
  const leaves=[...packet.payload_inventory.payloads,{path:cp+"/SOURCE_PACKET.json",pin:input.packet.pin,role:"packet"},{path:cp+"/reproduction/PREPACKET_PAYLOADS.json",pin:packet.payload_inventory.prepacket,role:"prepacket"}];
  check("overlay.expected_leaf_count",leaves.length===76&&new Set(leaves.map(x=>x.path)).size===76);
  const wanted=new Map(leaves.map(x=>[x.path,x]));
  const queue=[{path:"",old:input.parentTree,now:input.tree}];
  while(queue.length){
    const batch=queue.splice(0,4);
    const results=await Promise.allSettled(batch.map(async p=>{
      const reads=await Promise.allSettled([p.old?get(p.old):Promise.resolve(null),get(p.now)]);
      for(const x of reads)if(x.status!=="fulfilled")throw x.reason;
      return {p,b:reads[0].value,a:reads[1].value};
    }));
    for(const result of results){
      if(result.status!=="fulfilled")throw result.reason;
      const {p,b,a}=result.value;
      pathNodes[p.path]={old:p.old,now:p.now};
      changedPaths.push(p.path);
      check("tree.canonical."+p.path,a.sha===p.now&&a.truncated===false&&G.treeHash(a.tree)===p.now&&(!b||(b.sha===p.old&&b.truncated===false&&G.treeHash(b.tree)===p.old)),{before:p.old,after:p.now});
      const bm=new Map((b?.tree||[]).map(e=>[e.path,e])),am=new Map(a.tree.map(e=>[e.path,e]));
      for(const [name,oldEntry] of bm){
        const now=am.get(name);
        check("tree.no_deletion."+p.path+"/"+name,!!now,{before:normalEntry(oldEntry),after:now?normalEntry(now):null});
      }
      for(const [name,now] of am){
        const before=bm.get(name),path=p.path?p.path+"/"+name:name;
        if(before&&eq(normalEntry(before),normalEntry(now)))continue;
        if(now.type==="tree"){
          check("tree.mode_and_kind."+path,now.mode==="040000"&&(!before||(before.type==="tree"&&before.mode==="040000")));
          if(path===graft.candidate_alias){
            check("overlay.exact_original_graft",!before&&now.sha===graft.subtree,{path,sha:now.sha,files:graft.complete_file_count});
            additions.push({path,mode:now.mode,type:"tree",sha:now.sha,already_audited_files:graft.complete_file_count});
          }else queue.push({path,old:before?.sha||null,now:now.sha});
        }else{
          const desired=wanted.get(path);
          check("overlay.additive_exact_leaf."+path,!before&&now.type==="blob"&&now.mode==="100644"&&!!desired&&now.sha===desired.pin.git_blob&&(!("size" in now)||now.size===desired.pin.bytes),{actual:normalEntry(now),expected:desired?.pin||null,previous:before?normalEntry(before):null});
          additions.push({path,mode:now.mode,type:now.type,sha:now.sha,bytes:now.size,expected:desired?.pin||null});
        }
      }
    }
    store(input.storePrefix+"tree_progress",{checks,additions,changedPaths,pathNodes,complete_fresh_nodes:Object.values(nodes),remaining:queue});
  }
  const fileAdds=additions.filter(x=>x.type==="blob"),grafts=additions.filter(x=>x.type==="tree");
  check("overlay.exact_file_set",eq(fileAdds.map(x=>x.path).sort(),leaves.map(x=>x.path).sort()));
  check("overlay.exact_counts",fileAdds.length===76&&grafts.length===1&&changedPaths.length===23,{files:fileAdds.length,grafts:grafts.length,changed_nodes:changedPaths.length});
  const checkout=input.checkout.json.paths;
  const wf=input.workflow.text;
  const block=wf.match(/^([ ]*)sparse-checkout:\s*\|\r?\n((?:\1[ ]+.*(?:\r?\n|$))*)/m);
  const sparse=block?block[2].split(/\r?\n/).map(s=>s.trim()).filter(Boolean).map(s=>s.replace(/^\//,"")):[];
  check("checkout.exact_sparse_list",eq(sparse,checkout.map(x=>x.path)),{selected:sparse.length,expected:checkout.length});
  check("checkout.unique_exact87",sparse.length===87&&new Set(sparse).size===87);
  const resolved=[];
  async function resolve(path,root){
    const seg=path.split("/");let sha=root,chain=[];
    for(let i=0;i<seg.length;i++){
      const tree=await get(sha);chain.push({path:seg.slice(0,i).join("/"),sha});
      const entry=tree.tree.find(e=>e.path===seg[i]);
      if(!entry)throw Error("Missing checkout path "+path);
      if(i===seg.length-1)return {path,entry,chain};
      if(entry.type!=="tree")throw Error("Non-directory checkout prefix "+path);
      sha=entry.sha;
    }
  }
  for(let start=0;start<checkout.length;start+=6){
    const results=await Promise.allSettled(checkout.slice(start,start+6).map(x=>resolve(x.path,input.tree)));
    for(let j=0;j<results.length;j++){
      const x=checkout[start+j],result=results[j];
      if(result.status!=="fulfilled")throw result.reason;
      const actual=result.value;
      resolved.push(actual);
      check("checkout.fresh_exact."+x.path,eq(normalEntry(actual.entry),normalEntry(x.entry))&&(!x.entry.size||actual.entry.size===x.entry.size)&&(!x.pin||actual.entry.sha===x.pin.git_blob),{actual:normalEntry(actual.entry),bytes:actual.entry.size,opaque_body_read:false});
    }
    store(input.storePrefix+"tree_progress",{checks,additions,changedPaths,pathNodes,complete_fresh_nodes:Object.values(nodes),checkout:resolved,remaining:[]});
  }
  const originals=input.originalMetadata.json;
  check("original_graft.root_authority",originals.subtree===graft.subtree||originals.subtree?.sha===graft.subtree||originals.subtree?.tree===graft.subtree,{metadata_subtree:originals.subtree,graft:graft.subtree});
  check("original_graft.complete389",originals.complete_files.length===389&&new Set(originals.complete_files.map(x=>x.path)).size===389);
  check("original_graft.no_reacquisition",originals.original_acquisitions===0&&originals.opaque_body_reads===0&&originals.local_commit_gets===0);
  const declaredNodes=input.whole.json.complete_fresh_nodes;
  for(const z of declaredNodes)check("whole.author_node_agreement."+z.path,pathNodes[z.path]?.now===z.tree.sha&&eq((nodes[z.tree.sha]?.tree||[]).map(normalEntry),z.tree.tree.map(normalEntry)));
  return {schema:"p196.prefixclock-native01-independent-whole-checkout.v1",candidate:input.candidate,tree:input.tree,parent:input.parent,parent_tree:input.parentTree,checks,check_count:checks.length,pass:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),all_additions:additions,changed_paths:changedPaths,complete_fresh_nodes:Object.values(nodes),changed_nodes:pathNodes,checkout:resolved,counts:{new_files:fileAdds.length,new_grafts:grafts.length,original_files:389,changed_nodes:changedPaths.length,checkout:resolved.length,fresh_canonical_nodes:Object.keys(nodes).length},original_whole_authority:graft.whole,original_acquisitions:0,opaque_body_reads:0,LOCAL_commit_GETs:0,compiler_invocations:0,proof_invocations:0,ref_actions:0};
}
