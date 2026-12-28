"use strict";
function verify(input){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),B=input.binding,tree=input.actual_tree,by=new Map(tree.tree.map(x=>[x.path,x]));
 ck("actual-core",input.commit.sha===B.source_commit&&input.commit.tree.sha===B.source_tree&&input.commit.parents.length===1&&input.commit.parents[0].sha===B.actual_parent);
 ck("complete-prefix-tree",tree.sha===B.source_subtree&&tree.truncated===false);
 ck("current-role-count",Object.keys(B.roles).length===85&&Object.keys(B.actual_role_leaves).length===85);
 ck("current-input-count",B.input_count===82);
 for(const [role,p]of Object.entries(B.roles)){
  const rel=p.path.slice(B.source_prefix.length+1),leaf=by.get(rel),proof=B.actual_role_leaves[role];
  ck("actual-role/"+role,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&proof.origin_commit===B.source_commit&&proof.root_tree===B.source_tree&&same(proof.pin,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
  let parent=B.source_tree,valid=true;const parts=p.path.split("/");
  for(let i=0;i<proof.path_chain.length;i++){const e=proof.path_chain[i];valid=valid&&e.parent_tree_sha===parent&&e.path===parts[i]&&e.mode===(i===parts.length-1?"100644":"040000")&&e.type===(i===parts.length-1?"blob":"tree");parent=e.sha;}
  ck("actual-role-chain/"+role,valid&&proof.path_chain.length===parts.length&&parent===p.git_blob);
 }
 for(const [path,p]of Object.entries(input.source_file_pins)){const e=by.get(path);ck("actual-core-file/"+path,e&&e.mode==="100644"&&e.type==="blob"&&e.sha===p.git_blob&&e.size===p.bytes);}
 const before=JSON.parse(JSON.stringify(input.core_contract)),after=JSON.parse(JSON.stringify(input.bound_contract));
 for(const k of B.documentary_changes.contract_fields){delete before[k];delete after[k];}
 ck("contract-only-four-fields",same(before,after));
 ck("bound-contract-current",input.bound_contract.reviewed_commit===B.source_commit&&input.bound_contract.actual_installer_core===B.source_commit&&input.bound_contract.source_identity_binding_pending===false&&input.bound_contract.current_approval===false);
 const rb=JSON.parse(JSON.stringify(input.core_readiness)),ra=JSON.parse(JSON.stringify(input.bound_readiness));
 for(const k of B.documentary_changes.readiness_fields){delete rb[k];delete ra[k];}
 ck("readiness-only-two-fields",same(rb,ra));
 ck("unarmed-current-source",input.bound_readiness.source_core===B.source_commit&&input.bound_readiness.source_identity_binding_pending===false&&input.bound_readiness.activation===false&&input.bound_readiness.native_run===null&&input.bound_readiness.current_controls.length===0);
 const failures=checks.filter(x=>!x.pass).map(x=>x.id);
 return{schema:"p196-next-eight-actual-binding-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,executable_changed:false,native_acceptance:false};
}
module.exports={verify};
