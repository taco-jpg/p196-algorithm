(function verifyWhole(I,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ok=(check,v,detail)=>{if(!v)throw Error(check);checks.push({check,result:"PASS",...(detail===undefined?{}:{detail})});};
 const entry=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha});
 const nodeByPath=new Map(I.nodes.map(n=>[n.path,n]));
 ok("exact sole fixed parent",I.commit.parents.length===1&&I.commit.parents[0].sha===I.fixed_parent.commit&&I.commit.tree.sha===I.tree);
 ok("canonical root exists",nodeByPath.get("").after_sha===I.tree);
 ok("75 unique additions",I.files.length===75&&new Set(I.files.map(x=>x.path)).size===75);
 for(const n of I.nodes){
  const a=n.actual.tree.map(entry),b=n.before_entries;
  ok("full after canonical hash "+n.path,n.actual.sha===n.after_sha&&G.treeHash(a)===n.after_sha&&!n.actual.truncated);
  if(n.before_sha)ok("full before canonical hash "+n.path,G.treeHash(b)===n.before_sha);
  else ok("new directory has empty before "+n.path,b.length===0);
  ok("no duplicate after entries "+n.path,new Set(a.map(x=>x.path)).size===a.length);
  const affected=I.files.filter(x=>x.path.startsWith(n.path?n.path+"/":""));
  const groups=new Map();for(const f of affected){const rest=f.path.slice(n.path?n.path.length+1:0),name=rest.split("/")[0];if(!groups.has(name))groups.set(name,[]);groups.get(name).push(f);}
  const am=new Map(a.map(x=>[x.path,x])),bm=new Map(b.map(x=>[x.path,x]));
  for(const old of b){
   if(!groups.has(old.path))ok("unchanged full entry "+(n.path?n.path+"/":"")+old.path,eq(am.get(old.path),old));
   else ok("only directory may change "+(n.path?n.path+"/":"")+old.path,old.type==="tree"&&am.get(old.path)?.type==="tree"&&old.mode===am.get(old.path).mode);
  }
  for(const now of a){
   if(!groups.has(now.path))ok("no unlisted new entry "+(n.path?n.path+"/":"")+now.path,bm.has(now.path));
   else{
    const full=(n.path?n.path+"/":"")+now.path,fs=groups.get(now.path);
    if(fs.length===1&&fs[0].path===full)ok("exact additive file "+full,!bm.has(now.path)&&now.mode==="100644"&&now.type==="blob"&&now.sha===fs[0].git_blob);
    else{const child=nodeByPath.get(full);ok("exact changed directory "+full,!!child&&now.mode==="040000"&&now.type==="tree"&&child.after_sha===now.sha&&child.before_sha===(bm.get(now.path)?.sha??null));}
   }
  }
  ok("all listed direct children exist "+n.path,[...groups.keys()].every(k=>am.has(k)));
 }
 for(const row of I.file_bindings){const exp=I.files.find(x=>x.path===row.path);ok("fresh candidate leaf "+row.path,!!exp&&row.type==="blob"&&row.mode==="100644"&&row.git_blob===exp.git_blob&&row.bytes===exp.bytes);}
 ok("all75 leaf bindings complete",I.file_bindings.length===I.files.length);
 for(const row of I.runtime_bindings){const exp=I.runtime.paths.find(x=>x.path===row.path);ok("exact runtime consumer leaf "+row.path,!!exp&&row.type==="blob"&&row.mode==="100644"&&row.git_blob===exp.git_blob&&row.bytes===exp.bytes);}
 ok("all135 runtime bindings complete",I.runtime_bindings.length===135&&new Set(I.runtime_bindings.map(x=>x.path)).size===135&&I.runtime.paths.length===135);
 ok("actual625 graft authority unchanged",I.actual625_original_graft.git_tree==="e435314c1a7a12d9000546d0adb37a2665d29f67"&&I.actual625_original_graft.files===172&&!I.files.some(x=>x.path.startsWith(I.actual625_original_graft.path+"/")));
 return {schema:"e8-seventh-source-prepare-whole-candidate-checks-v1",status:"PASS_FRESH_COMPLETE_ADDITIVE_CANDIDATE",candidate:I.commit.sha,tree:I.tree,fixed_parent:I.fixed_parent,check_count:checks.length,passed:checks.length,failed:0,checks,counts:{additions:75,changed_canonical_nodes:I.nodes.length,runtime_leaves:135,overwrites:0,deletions:0,unlisted_changes:0},actions:{original_requests:0,opaque_reads:0,local_source_gets:0,runtime:0,refs:0}};
})
