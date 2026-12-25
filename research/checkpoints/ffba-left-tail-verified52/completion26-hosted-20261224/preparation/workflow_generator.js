function workflow26(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing25 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion25Manifest");
 for(const[a,v]of[
 ["completion25","completion26"],["COMPLETION25","COMPLETION26"],["exact364","exact380"],["EXACT364","EXACT380"],["accepted364","accepted380"],["Reuse364","Reuse380"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==364','control["accepted_pairs"]==380'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion24 artifact","original partially successful completion25 artifact"],
 ["17816883640","17820976277"],["226564757","249564181"],["0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4","a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c"],
 [load("completion25Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
