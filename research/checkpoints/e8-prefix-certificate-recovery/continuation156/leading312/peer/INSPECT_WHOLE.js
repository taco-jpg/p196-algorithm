async function inspectLeading312Whole(){
 const Q="pg_leading312_native_genuine01_",by=load(Q+"by_role"),P=JSON.parse(by.packet.text),H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")");
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const graft=P.source_original_graft,graftPath=graft.path,graftSha=graft.tree;
 const nodes=[],additions=[],changes=[],grafts=[],checks=[];
 const C=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 let jobs=[{path:"",old:P.fixed_parent.tree,now:"6c7af421a820f617ab229d6d31aafd638551d0e1"}];
 while(jobs.length){
  const next=[];
  for(let off=0;off<jobs.length;off+=4){
   const rs=await Promise.allSettled(jobs.slice(off,off+4).map(async j=>({j,before:j.old?await tr(j.old,true):null,after:await tr(j.now,true)})));
   for(const r of rs){if(r.status!=="fulfilled")throw r.reason;const {j,before,after}=r.value;
    nodes.push({path:j.path,before,after});
    C("tree.canonical."+j.path,G.treeHash(after.tree)===j.now&&(!before||G.treeHash(before.tree)===j.old));
    const bm=new Map((before?.tree||[]).map(e=>[e.path,e])),am=new Map(after.tree.map(e=>[e.path,e]));
    for(const name of new Set([...bm.keys(),...am.keys()])){
     const b=bm.get(name),a=am.get(name),path=j.path?j.path+"/"+name:name;
     if(b&&a&&eq(clean(b),clean(a)))continue;
     if(!a){changes.push({kind:"deletion",path,before:b});continue;}
     if(b&&(b.type!=="tree"||a.type!=="tree")){changes.push({kind:"overwrite_or_type_change",path,before:b,after:a});continue;}
     if(path===graftPath){C("graft.exact_hash",!b&&a.type==="tree"&&a.mode==="040000"&&a.sha===graftSha);grafts.push({path,entry:a});continue;}
     if(a.type==="tree")next.push({path,old:b?.sha||null,now:a.sha});
     else if(!b)additions.push({...clean(a),path,...(a.size!==undefined?{size:a.size}:{})});
    }
   }
  }
  store(Q+"whole_partial",{nodes,additions,changes,grafts,checks});
  jobs=next;
 }
 C("whole.no_deletions_or_overwrites",changes.length===0,{changes});
 C("whole.nodes14",nodes.length===14,{actual:nodes.length});
 C("whole.blob_additions68",additions.length===68,{actual:additions.length});
 C("whole.one_graft",grafts.length===1);
 const expected=P.pre_packet_files.map(x=>({path:x.path,mode:x.mode||"100644",type:x.type||"blob",sha:x.pin?.git_blob||x.sha||x.git_blob}));
 expected.push({path:P.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:by.packet.pin.git_blob});
 const expectedMap=new Map(expected.map(e=>[e.path,e]));
 for(const a of additions){const e=expectedMap.get(a.path);C("whole.expected_addition."+a.path,!!e&&eq(clean(a),clean(e)));expectedMap.delete(a.path);}
 C("whole.no_unlisted_or_omitted_additions",expectedMap.size===0,{remaining:[...expectedMap.keys()]});
 const commit=load("pg_commit_67e336afc822ff588910d2387196a683dd1f770a");
 C("commit.tree",commit.tree.sha==="6c7af421a820f617ab229d6d31aafd638551d0e1");
 C("commit.sole_parent",commit.parents.length===1&&commit.parents[0].sha===P.fixed_parent.commit);
 return{schema:"p196.leading312-native01-independent-fresh-whole.v1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",subject:{candidate:commit.sha,tree:commit.tree.sha,parent:P.fixed_parent},commit,checks,nodes,additions,grafts,changes,counts:{checks:checks.length,nodes:nodes.length,blob_additions:additions.length,grafts:grafts.length}};
}
