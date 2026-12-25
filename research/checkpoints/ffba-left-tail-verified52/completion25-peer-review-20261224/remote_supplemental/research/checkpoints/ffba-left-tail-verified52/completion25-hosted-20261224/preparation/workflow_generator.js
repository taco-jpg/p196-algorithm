function workflow25(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing24 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion24Manifest");
 for(const[a,v]of[
 ["completion24","completion25"],["COMPLETION24","COMPLETION25"],["exact352","exact364"],["EXACT352","EXACT364"],["accepted352","accepted364"],["Reuse352","Reuse364"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==352','control["accepted_pairs"]==364'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion23 artifact","original partially successful completion24 artifact"],
 ["17814918344","17816883640"],["213179101","226564757"],["9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57","0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4"],
 [load("completion24Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
