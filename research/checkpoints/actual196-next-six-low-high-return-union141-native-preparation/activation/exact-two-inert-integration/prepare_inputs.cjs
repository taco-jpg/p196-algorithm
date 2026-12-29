"use strict";
const {H}=require("./hash_runtime.cjs");
function create(P){
 const C=P.contract,V=P.vector,L=P.source_leaves,S=P.scope_text;
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const requireThat=(v,m)=>{if(!v)throw Error(m);};
 const hex=s=>typeof s==="string"&&/^[0-9a-f]{40}$/.test(s);
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 requireThat(C.source_core==="ef5dfd3fb737b02c105bb639615c7a5126c9ced3","Unexpected runtime source");
 requireThat(equal(H(S),pin(C.prepared_scope_pin)),"Prepared scope text differs");
 const scope=JSON.parse(S);
 requireThat(scope.status==="PREPARED"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null,"Scope was already frozen");
 requireThat(scope.new_module_count===2&&scope.new_endpoint_count===8&&scope.new_native_stages===6&&scope.old_module_count===141,"Scope differs");
 requireThat(V.length===37&&V.filter(x=>x.type==="blob").length===35&&V.filter(x=>x.type==="tree").length===2,"Graft scope differs");
 requireThat(L.length===1467,"Complete source leaf inventory differs");
 requireThat(C.reviewers.root!==C.reviewers.independent,"Reviewers are not distinct");
 function integration(M){
  requireThat(M.commit&&hex(M.commit.sha)&&hex(M.commit.tree.sha),"Actual inactive base commit required");
  requireThat(M.root_tree.sha===M.commit.tree.sha&&!M.root_tree.truncated&&!M.workflow_tree.truncated&&!M.runtime_tree.truncated&&!M.parser_tree.truncated,"Complete actual base trees required");
  for(const x of C.fixed_root_trees)requireThat(M.root_tree.tree.some(y=>y.path===x.path&&y.type==="tree"&&y.sha===x.sha),"Fixed root tree differs: "+x.path);
  requireThat(!M.workflow_tree.tree.some(x=>x.path==="research-serotine95-next-history.yml"),"Exact2 workflow is already active");
  const owned=M.workflow_tree.tree.filter(x=>/^(research-serotine95-|research-serotine134-)/.test(x.path));
  requireThat(owned.every(x=>x.path==="research-serotine95-metadata.yml"),"A receiver or other owned workflow is still active; use its later retired head");
  for(const x of C.fixed_root_control_leaves)requireThat(M.root_control_leaves.some(y=>y.path===x.path&&y.sha===x.sha&&y.mode===x.mode),"Root control leaf differs: "+x.path);
  requireThat(M.root_control_directory_sha===C.root_control_directory.sha,"Current Root control subtree differs");
  requireThat(M.independent_control_directory_sha===null||M.independent_control_directory_sha===C.independent_control_directory.sha,"Independent control directory collision");
  requireThat(M.parser_review_directory_sha===null||M.parser_review_directory_sha===C.parser_review_directory.sha,"Parser review directory collision");
  for(const x of C.parser.source_leaves)requireThat(M.parser_tree.tree.some(y=>y.path===x.path&&y.sha===x.sha&&y.mode===x.mode&&y.type===x.type),"Current parser ordinary input differs: "+x.path);
  const current=new Map(M.runtime_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const delta=new Map(V.filter(x=>x.type==="blob").map(x=>[x.path.slice(C.source_prefix.length+1),x]));
  let unchanged=0,changed=0,alreadyCurrent=0;
  for(const x of L){
   const now=current.get(x.path),v=delta.get(x.path);
   if(!v){requireThat(now&&now.sha===x.sha&&now.mode===x.mode,"Unchanged runtime leaf differs: "+x.path);unchanged++;continue;}
   const actual=now?now.sha:null;
   requireThat(actual===v.expected_before||actual===v.sha,"Runtime graft collision: "+x.path);
   if(now)requireThat(now.mode===v.mode,"Runtime graft mode differs: "+x.path);
   if(actual===v.sha)alreadyCurrent++;else changed++;
  }
  const tree_elements=V.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));
  requireThat(tree_elements.every(x=>x.path.startsWith("research/")),"Integration must remain inactive");
  return {schema:"p196-exact-two-inert-tree-request-v1",base_commit:M.commit.sha,parent_sha:M.commit.sha,tree_request:{repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:M.commit.tree.sha,tree_elements},verification:{source_leaves:L.length,unchanged_source_leaves:unchanged,current_delta_leaves:35,changed_delta_leaves:changed,already_current_delta_leaves:alreadyCurrent,graft_entries:tree_elements.length,parser_inputs:C.parser.source_leaves.length,root_control_leaves:C.fixed_root_control_leaves.length,workflow_absent:true},scope_status:"PREPARED",ref_action:null,workflow_activation:false};
 }
 function activation(I){
  requireThat(I&&hex(I.sha)&&I.tree&&hex(I.tree.sha)&&Array.isArray(I.parents)&&I.parents.length===1&&hex(I.parents[0].sha),"Actual returned integration commit metadata required");
  const values={status:"FROZEN",source_commit:C.source_core,activation_base:I.sha,root_control_review:C.controls.root,independent_control_review:C.controls.independent};
  requireThat(equal(Object.keys(values),C.freeze_fields),"Exactly five freeze fields required");
  let text=S;const frames=[];
  for(const key of C.freeze_fields){
   const before='  '+JSON.stringify(key)+': '+JSON.stringify(scope[key])+',';
   const after='  '+JSON.stringify(key)+': '+JSON.stringify(values[key])+',';
   requireThat(text.split(before).length===2,"Ambiguous scope freeze field: "+key);
   text=text.replace(before,after);frames.push({key,before,after});
  }
  let inverse=text;for(const f of frames.slice().reverse())inverse=inverse.replace(f.after,f.before);
  requireThat(inverse===S,"Unexpected scope change");
  const frozen=JSON.parse(text),strip=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!C.freeze_fields.includes(k)));
  requireThat(equal(strip(scope),strip(frozen)),"Non-freeze scope content changed");
  return {schema:"p196-exact-two-activation-tree-request-v1",activation_base:I.sha,parent_sha:I.sha,freeze_fields:values,frozen_scope_pin:H(text),frozen_scope_text:text,tree_request:{repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:I.tree.sha,tree_elements:[{path:C.source_prefix+"/scope.json",mode:"100644",type:"blob",content:text},{path:C.workflow_path,mode:"100644",type:"blob",sha:C.workflow_pin.git_blob}]},changed_paths:[C.source_prefix+"/scope.json",C.workflow_path],ref_action:null,workflow_activation:false,qualification:"This is inert request data. Only Root may create/publish the sole activation child, after the receiver has retired."};
 }
 return {integration,activation};
}
module.exports={create};
