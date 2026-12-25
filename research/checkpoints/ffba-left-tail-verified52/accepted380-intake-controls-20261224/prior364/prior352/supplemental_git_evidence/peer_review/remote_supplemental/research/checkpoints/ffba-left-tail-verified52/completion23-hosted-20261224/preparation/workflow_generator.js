function workflow23(old,manifestSha,m) {
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing22 workflow "+a);s=s.split(a).join(String(v));};
 for(const[a,v]of[
 ["completion22","completion23"],["COMPLETION22","COMPLETION23"],["exact328","exact337"],["EXACT328","EXACT337"],["accepted328","accepted337"],["Reuse328","Reuse337"],
 ["exact25 source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==328','control["accepted_pairs"]==337'],
 ['control["new_modules"]==25 and control["new_endpoint_audits"]==57','control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify25 new modules and57 endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion21 artifact","original partially successful completion22 artifact"],
 ["17811232309","17813351885"],["183258746","198315132"],["3c234a434de1d22c3c1b88eddc077a2c8de55a66315cebec059c03d944e48763","d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5"],
 [load("completion22Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
