async function verifyScopedStage(tools,H,spec){
const api="https://api.github.com/repos/taco-jpg/p196-algorithm";
async function get(path){const r=await tools.mcp__codex_apps__github_fetch({url:api+path});if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("Git read "+path);return JSON.parse(r.structuredContent.content);}
async function both(paths){const rs=await Promise.allSettled(paths.map(get));const errors=rs.filter(r=>r.status!=="fulfilled");if(errors.length)throw Error(errors.map(r=>String(r.reason)).join("; "));return rs.map(r=>r.value);}
const [c,p]=await both(["/git/commits/"+spec.commit,"/git/commits/"+spec.parent]);
if(c.sha!==spec.commit||c.tree.sha!==spec.tree||c.parents.length!==1||c.parents[0].sha!==spec.parent||p.tree.sha!==spec.parent_tree)throw Error("commit boundary");
const names=spec.prefix.split("/"),ancestors=[];let old=spec.parent_tree,cur=spec.tree;
const treeMap=t=>{if(new Set(t.tree.map(e=>e.path)).size!==t.tree.length)throw Error("duplicate tree entry");return Object.fromEntries(t.tree.map(e=>[e.path,{mode:e.mode,type:e.type,sha:e.sha}]));};
const norm=x=>JSON.stringify(Object.fromEntries(Object.entries(x).sort(([a],[b])=>a.localeCompare(b))));
for(let i=0;i<names.length;i++){
 const [a,b]=await both(["/git/trees/"+old,"/git/trees/"+cur]);
 if(a.sha!==old||b.sha!==cur||a.truncated||b.truncated)throw Error("tree identity");
 const am=treeMap(a),bm=treeMap(b),n=names[i],ae=am[n],be=bm[n];delete am[n];delete bm[n];
 if(norm(am)!==norm(bm)||!be||be.type!=="tree"||be.mode!=="040000")throw Error("outside scope or owned tree");
 if(i===names.length-1){if(ae)throw Error("owned prefix was present");ancestors.push({component:n,before:old,after:cur,owned_tree:be.sha,previously_absent:true,outside_equal:true});cur=be.sha;}
 else{if(!ae||ae.type!=="tree")throw Error("base ancestor");ancestors.push({component:n,before:old,after:cur,old_child:ae.sha,new_child:be.sha,outside_equal:true});old=ae.sha;cur=be.sha;}
}
const t=await get("/git/trees/"+cur+"?recursive=1");if(t.sha!==cur||t.truncated)throw Error("owned recursive identity");
const leaves=t.tree.filter(e=>e.type!=="tree"),expected=new Map(spec.files.map(x=>[x.path,x]));
if(expected.size!==spec.files.length||leaves.length!==expected.size||new Set(leaves.map(e=>e.path)).size!==leaves.length)throw Error("leaf count");
for(const e of leaves){const p=expected.get(e.path);if(!p||e.mode!=="100644"||e.type!=="blob"||e.sha!==p.git_blob||e.size!==p.bytes)throw Error("leaf pin "+e.path);}
const reads=[];
for(let start=0;start<spec.files.length;start+=8){
 const rs=await Promise.allSettled(spec.files.slice(start,start+8).map(async p=>{
  const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:spec.commit,path:spec.prefix+"/"+p.path,encoding:"utf-8"});
  const raw=r.structuredContent?.content;if(r.isError||typeof raw!=="string")throw Error("file read "+p.path);
  const pin=H.pin(raw);if(pin.git_blob!==p.git_blob||pin.bytes!==p.bytes||pin.sha256!==p.sha256)throw Error("full committed pin "+p.path);
  return {path:p.path,...pin,full_committed_text_readback:true};
 }));
 const errors=rs.filter(r=>r.status!=="fulfilled");for(const r of rs)if(r.status==="fulfilled")reads.push(r.value);
 store(spec.partial_key,{commit:spec.commit,owned_tree:cur,expected:spec.files.length,completed:reads.length,reads});
 if(errors.length)throw Error(errors.map(r=>String(r.reason)).join("; "));
}
return {schema:"p196-source-stage-direct-boundary-v1",status:"PASS_EXACT_SCOPED_TREE_AND_FULL_COMMITTED_TEXTS",commit:spec.commit,tree:spec.tree,sole_parent:spec.parent,parent_tree:spec.parent_tree,owned_prefix:spec.prefix,owned_tree:cur,owned_files:leaves.length,ancestor_checks:ancestors,leaf_pins:leaves.map(e=>({path:e.path,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size})),full_committed_reads:reads,subject_invocations:0,original_artifact_acquisitions:0};
}
