return function(H,T,actualRaw,inputRaw,sourceResultRaw){
"use strict";
const checks=[];function need(v,m){if(!v)throw Error(m);checks.push(m);}
function same(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));if(typeof a!=="object")return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));}
const A=JSON.parse(actualRaw),I=JSON.parse(inputRaw),S=JSON.parse(sourceResultRaw);
need(H.pin(inputRaw).git_blob==="a23fc00eef6905ae3d6539ac21f1b9919e8fecc9"&&same(H.pin(inputRaw),A.source_input),"Exact whole source input");
need(H.pin(sourceResultRaw).git_blob==="552c73e8ba862d867543cfc66038d028cba004e3"&&same(H.pin(sourceResultRaw),A.source_result),"Exact source proof carry");
need(A.schema==="p196.navigation-restoration-repair.actual.v1"&&A.stages.length===2&&same(A.base,I.base),"Exact actual scope");
const originalForest={};
function clean(entries){return entries.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}));}
for(const [role,r] of Object.entries(I.records)){
 if(!role.startsWith("tree:"))continue;
 need(same(H.pin(r.complete_utf8),r.identity),"Whole base provider "+role);
 const v=JSON.parse(r.complete_utf8);
 need(!v.truncated&&T(H,v.tree).sha===v.sha,"Native base tree "+role);
 originalForest[role.slice(5)]=clean(v.tree);
}
function parent(path){const i=path.lastIndexOf("/");return i<0?"":path.slice(0,i);}
function basename(path){return path.slice(path.lastIndexOf("/")+1);}
function tuple(entry){return{mode:entry.mode,type:entry.type,git_blob:entry.sha,bytes:entry.size};}
function leaf(forest,path){const e=(forest[parent(path)]||[]).find(e=>e.path===basename(path));if(!e||e.type!=="blob")throw Error("Missing complete leaf "+path);return e;}

function cloneForest(f){return Object.fromEntries(Object.entries(f).map(([k,v])=>[k,v.map(e=>({...e}))]));}
function changeLeaf(f,path,replacement,expectPresent){
 const parts=path.split("/");
 function walk(dir,i){
  if(!Object.hasOwn(f,dir))f[dir]=[];
  const entries=f[dir],name=parts[i],idx=entries.findIndex(e=>e.path===name);
  if(i===parts.length-1){
   if(expectPresent&&idx<0)throw Error("Mutation missing source");
   if(!expectPresent&&idx>=0)throw Error("Mutation destination exists");
   if(replacement===null)entries.splice(idx,1);
   else if(idx>=0)entries[idx]={path:name,...replacement};
   else entries.push({path:name,...replacement});
  }else{
   if(idx>=0&&entries[idx].type!=="tree")throw Error("Non-directory ancestor");
   const child=dir?dir+"/"+name:name;
   if(idx>=0&&!Object.hasOwn(f,child))throw Error("Unprovided changed ancestor");
   walk(child,i+1);
   if(f[child].length===0){if(idx>=0)entries.splice(idx,1);delete f[child];}
   else{
    const e={path:name,mode:"040000",type:"tree",sha:T(H,f[child]).sha};
    if(idx>=0)entries[idx]=e;else entries.push(e);
   }
  }
 }
 walk("",0);
}
function applyStage(f,ops){
 const seen=new Set();
 for(const op of ops){
  if(seen.has(op.path))throw Error("Duplicate/self-map extension");
  seen.add(op.path);
  const got=tuple(leaf(f,op.path));
  if(!same(got,op.before))throw Error("Exact operation before tuple");
  if(op.operation==="R"){
   if(seen.has(op.destination))throw Error("Extension relocation destination");
   seen.add(op.destination);
   if(!same(op.before,op.after))throw Error("Extension relocation must preserve the complete tuple");
   changeLeaf(f,op.path,null,true);
   changeLeaf(f,op.destination,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},false);
  }else if(op.operation==="M"){
   if(same(op.before,op.after))throw Error("Extension modification preimage");
   changeLeaf(f,op.path,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},true);
  }else throw Error("Unsupported finite operation");
 }
 return f;
}

function diff(a,b,path=""){
 const aa=new Map((a[path]||[]).map(e=>[e.path,e])),bb=new Map((b[path]||[]).map(e=>[e.path,e])),out=[];
 for(const name of [...new Set([...aa.keys(),...bb.keys()])].sort()){
  const x=aa.get(name),y=bb.get(name),full=path?path+"/"+name:name;
  if(x&&y&&x.type===y.type&&x.mode===y.mode&&x.sha===y.sha)continue;
  if((!x||x.type==="tree")&&(!y||y.type==="tree")){
   if(x&&!a[full]||y&&!b[full])throw Error("Incomplete changed subtree "+full);
   out.push(...diff(a,b,full));
  }else{
   if(x?.type==="tree"||y?.type==="tree")throw Error("Unexpected file/directory change");
   out.push({operation:x?(y?"M":"D"):"A",path:full,before:x?tuple(x):null,after:y?tuple(y):null});
  }
 }
 return out;
}

function root(f){return T(H,f[""]).sha;}
function joins(f,label){for(const p of Object.keys(f).filter(Boolean)){const e=(f[parent(p)]||[]).find(x=>x.path===basename(p));need(e?.type==="tree"&&e.sha===T(H,f[p]).sha,label+" parent join "+p);}}
joins(originalForest,"Base");
let prior=originalForest,priorCommit=I.base.commit;
const forests=[],commits=[],allProviders=[],created=[];
for(let n=0;n<2;n++){
 const stage=A.stages[n],expected=S.stages[n];
 need(stage.index===n+1&&stage.tree_providers.length===expected.complete_tree_recipes.length&&same(A.operations[n],expected.operations),"Exact finite stage "+n);
 need(same(H.pin(stage.commit.complete_utf8),stage.commit.identity),"Whole actual commit "+n);
 const c=JSON.parse(stage.commit.complete_utf8);
 need(c.tree.sha===expected.target.tree&&same(c.parents.map(x=>x.sha),[priorCommit]),"Actual sole parent "+n);
 need(stage.creation.state==="ACTUAL_COMMIT_READBACK"&&stage.creation.attempts===1&&stage.creation.response.structuredContent.sha===c.sha&&stage.creation.request.tree_sha===c.tree.sha&&stage.creation.request.parent_sha===priorCommit&&stage.creation.request.message===c.message,"Actual commit request/readback "+n);
 const f=cloneForest(prior);
 if(n===0){delete f["reproduction/original-snapshots/d249-to-cb552"];delete f["reproduction/original-snapshots"];}
 const got=new Set();
 for(const r of stage.tree_providers){
  need(!got.has(r.path),"Unique actual changed directory");got.add(r.path);
  const expectedTree=expected.complete_tree_recipes.find(x=>x.path===r.path);
  need(expectedTree&&same(H.pin(r.complete_utf8),r.identity),"Whole actual tree provider "+r.path);
  const v=JSON.parse(r.complete_utf8);
  need(!v.truncated&&v.sha===expectedTree.sha&&T(H,v.tree).sha===v.sha,"Native actual tree "+r.path);
  const norm=entries=>clean(entries).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  need(same(norm(v.tree),norm(expectedTree.entries)),"Complete actual tuple set "+r.path);
  need(r.creation.state==="ACTUAL_COMPLETE_TREE_READBACK"&&[0,1].includes(r.creation.create_attempts),"Bounded tree request "+r.path);
  if(r.creation.create_attempts===1){
   need(r.creation.returned_sha===v.sha&&r.creation.request.base_tree_sha===null,"Created exact native tree "+r.path);
   const bare=entries=>entries.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
   need(same(bare(r.creation.request.tree_elements),bare(v.tree)),"Whole creation entry domain "+r.path);created.push(v.sha);
  }
  f[r.path]=clean(v.tree);allProviders.push({stage:n+1,path:r.path,sha:v.sha,identity:r.identity});
 }
 need(root(f)===c.tree.sha&&root(prior)===expected.source.tree,"Complete actual root "+n);joins(f,"Stage"+(n+1));
 forests.push(f);commits.push(c);prior=f;priorCommit=c.sha;
}
need(commits[0].sha==="8abb9cd120c1f9a5dbfc67f43d574fbf4c29256e"&&commits[1].sha==="d64a6e012660eddb05f48b04ad2f197dbe056e40","Exact materialized commit identities");
need(root(forests[1])==="77ffdfd06ea4810981d27afdd04c03c970a98a86"&&A.actual_target.commit===commits[1].sha&&A.actual_target.tree===root(forests[1]),"Exact detached final target");

const undoneM=applyStage(cloneForest(forests[1]),A.operations[1].slice().reverse().map(op=>({...op,before:op.after,after:op.before})));
need(root(undoneM)===root(forests[0]),"Whole actual six-M inverse");
for(const p of Object.keys(forests[0]))need(T(H,undoneM[p]).sha===T(H,forests[0][p]).sha,"Every stage1 directory restored "+p);
const undone=applyStage(undoneM,A.operations[0].slice().reverse().map(op=>({...op,path:op.destination,destination:op.path})));
need(root(undone)===I.base.tree&&same(Object.keys(undone).sort(),Object.keys(originalForest).sort()),"Whole actual three-R inverse");
for(const p of Object.keys(originalForest))need(T(H,undone[p]).sha===T(H,originalForest[p]).sha,"Every base directory restored "+p);
const delta=diff(originalForest,forests[1]);
need(same(delta,S.combined_path_delta),"Complete actual path delta equals reviewed source");
const counts=Object.fromEntries(["A","M","D"].map(k=>[k,delta.filter(x=>x.operation===k).length]));
need(same(counts,{A:3,M:4,D:3})&&A.actual_target.files===I.base.files+counts.A-counts.D,"Exact count-neutral projection");
for(const e of originalForest[""]){if(["docs","reproduction"].includes(e.path))continue;need(same(e,forests[1][""].find(x=>x.path===e.path)),"Literal actual root branch "+e.path);}
need(forests[1][""].find(x=>x.path==="lean").sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f","Entire actual Lean tree literal");
const pairs=JSON.parse(I.records["pairs.json"].complete_utf8).pairs;
for(const p of pairs)need(leaf(forests[1],p.destination).sha===p.after.identity.git_blob&&leaf(forests[1],p.destination).size===p.after.identity.bytes,"Actual afterimage membership "+p.destination);
need(leaf(forests[1],"reproduction/verification/original-snapshots/d249-to-cb552/files.json").sha==="4e40196b7c41a4fb64f422640440148c917be028","Complete resolver map remains literal");
need(same(tuple(leaf(originalForest,"docs/audit/documentation_language_exceptions.json")),tuple(leaf(forests[1],"docs/audit/documentation_language_exceptions.json"))),"Language manifest literal");
need(new Set(created).size===13&&allProviders.length===15,"Thirteen new and two reused native providers");
need(same(A.constraints,{refs_updated:0,main_updated:false,physical_adoption:null,native_execution:false,original_Actions_requests:0,gzip_link_change_selected:false,raw_preservation_map_write:false}),"Action and acceptance boundaries");
return{schema:"p196.navigation-restoration-repair.actual-result.v1",status:"PASS_DETACHED_ACTUAL_TWO_STAGE_TREE_AND_INVERSES",actual:H.pin(actualRaw),source_input:H.pin(inputRaw),source_result:H.pin(sourceResultRaw),checks:checks.length,base:I.base,actual_commits:commits.map(c=>({commit:c.sha,tree:c.tree.sha,parents:c.parents.map(x=>x.sha)})),actual_target:A.actual_target,complete_actual_providers:allProviders,tree_creations:13,existing_tree_reuses:2,commit_creations:2,delta:counts,logical_operations:{R:3,M:6},unchanged_base_leaf_count:121867,whole_native_inverse:true,source_pair_scope:"Exact six pairs/69 spans carried from authenticated source input/result; all afterimages are actual leaf members.",native_acceptance:null,full_repository_runtime:null,physical_adoption:null,ref_updates:0,qualification:"Immutable detached objects and complete finite changed-directory closure, not a new recursive census or execution of layout/reference/language/restoration/Lean commands.",checks_log:checks};
};