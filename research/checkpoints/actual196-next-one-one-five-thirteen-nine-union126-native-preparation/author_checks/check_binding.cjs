"use strict";
function checkBinding(texts,hash,inputs){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const raw=k=>{if(typeof texts[k]!=="string")throw Error("Missing complete ordinary input "+k);return texts[k];};
 const json=k=>JSON.parse(raw(k));const b=json("binding:actual"),contract=json("current:CONTROL_REVIEW_CONTRACT.json"),ready=json("binding:readiness");
 const code=raw("current:prepare_next_history_gate.py");
 const pins=JSON.parse(code.slice(code.indexOf("INPUT_PINS=")+11,code.indexOf("\nCONTROL_PATHS=")));
 const samePin=(a,z)=>a&&z&&["bytes","sha256","git_blob"].every(k=>a[k]===z[k]);
 const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
 const eq=(a,z)=>JSON.stringify(stable(a))===JSON.stringify(stable(z));
 ck("actual source commit",b.source_commit===inputs.source_commit&&b.actual_source_metadata.sha===inputs.source_commit&&contract.reviewed_commit===inputs.source_commit&&contract.actual_installer_core===inputs.source_commit&&contract.source_identity_binding_pending===false&&ready.source_commit===inputs.source_commit&&ready.source_identity_binding_pending===false&&ready.activation_ready===false&&ready.current_approval===false);
 ck("actual source tree",b.source_tree===b.actual_source_metadata.tree.sha&&/^[0-9a-f]{40}$/.test(b.source_tree));
 ck("sole actual DATA parent",b.actual_source_parent===inputs.data_commit&&b.actual_data_snapshot===inputs.data_commit&&b.actual_source_metadata.parents.length===1&&b.actual_source_metadata.parents[0].sha===inputs.data_commit);
 const byPath=new Map();
 for(const role of b.actual_runtime_roles){
  const name=role.path.slice(inputs.current_prefix.length+1),leaf=role.actual_leaf;
  let tree=b.source_tree,ok=role.path.startsWith(inputs.current_prefix+"/")&&samePin(hash(raw("current:"+name)),role)&&samePin(contract.roles[role.role],role)&&contract.roles[role.role].path===role.path;
  const parts=role.path.split("/");
  ok=ok&&role.path_chain.length===parts.length;
  role.path_chain.forEach((entry,i)=>{ok=ok&&entry.tree===tree&&entry.path===parts[i];if(i+1<parts.length){ok=ok&&entry.type==="tree"&&entry.mode==="040000";tree=entry.sha;}else ok=ok&&entry.type==="blob"&&entry.mode==="100644"&&entry.sha===role.git_blob&&entry.size===role.bytes;});
  ok=ok&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===role.git_blob&&leaf.size===role.bytes;
  ck("actual role "+role.role,ok);byPath.set(name,role);
 }
 for(const [name,pin]of Object.entries(pins))ck("actual input "+name,samePin(pin,b.input_pins[name])&&samePin(pin,byPath.get(name))&&samePin(hash(raw("current:"+name)),pin));
 ck("exact role/input counts",b.actual_runtime_roles.length===77&&byPath.size===77&&Object.keys(contract.roles).length===77&&Object.keys(pins).length===74&&Object.keys(b.input_pins).length===74&&b.counts.runtime_roles===77&&b.counts.input_pins===74&&ready.runtime_role_count===77&&ready.input_pin_count===74);
 const d=b.actual_parent_diff;
 ck("exact23 actual parent paths",d.length===23&&new Set(d.map(x=>x.path)).size===23&&d.filter(x=>x.change==="ADD").length===3&&d.filter(x=>x.change==="MODIFY").length===20&&d.every(x=>x.path.startsWith(inputs.current_prefix+"/")&&x.after.type==="blob"&&x.after.mode==="100644")&&d.every(x=>x.change==="ADD"?x.before===null:x.before&&x.before.sha!==x.after.sha)&&b.activation_ready===false&&b.current_approval===false&&b.native_acceptance===false);
 const cache=json("current:ORIGIN_CACHE_BINDING.json"),manifest=json("current:GIT_ORIGIN_CACHE_MANIFEST.json");
 ck("actual cache binding",eq(b.cache_binding,cache)&&cache.snapshot_commit===inputs.data_commit&&cache.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&cache.address_count===517&&cache.original_api_commit_count===115&&cache.opaque_member_count===48&&samePin(hash(raw("current:GIT_ORIGIN_CACHE_MANIFEST.json")),cache.manifest_origin)&&manifest.entries.length===517&&b.task33_selected===false);
 return {schema:"p196-task42-current-source-binding-reproduction-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0};
}
module.exports={check:checkBinding};
