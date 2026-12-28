"use strict";
module.exports=function checkCurrentBinding(input,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 const identity=JSON.parse(input.bindingFiles["binding/ACTUAL_SOURCE_BINDING.json"]);
 const proofDocument=JSON.parse(input.bindingFiles["binding/ACTUAL_GIT_LEAVES.json"]),proofs=proofDocument.files;
 for(const [p,t]of Object.entries(input.files)){
  const h=H(t),leaf=proofs[p]&&proofs[p].leaf;
  C("actual complete core leaf "+p,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===h.git_blob&&leaf.size===h.bytes);
 }
 for(const [role,pin]of Object.entries(identity.roles))C("current actual role "+role,proofs[pin.path.slice(input.prefix.length+1)]&&proofs[pin.path.slice(input.prefix.length+1)].git_blob===pin.git_blob);
 for(const [p,pin]of Object.entries(identity.input_pins))C("current actual input "+p,proofs[p]&&proofs[p].git_blob===pin.git_blob&&proofs[p].sha256===pin.sha256&&proofs[p].bytes===pin.bytes);
 C("actual source sole DATA parent",identity.source_actual_commit_metadata.parents.length===1&&identity.source_actual_commit_metadata.parents[0].sha===input.data.commit);
 C("actual unchanged cache subtree",input.coreCacheTree===JSON.parse(input.files["ORIGIN_CACHE_BINDING.json"]).snapshot_cache_tree);
 C("all89 roles and86 inputs bound",Object.keys(identity.roles).length===89&&Object.keys(identity.input_pins).length===86);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-next-seven-return-frontier-actual-binding-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed};
};
