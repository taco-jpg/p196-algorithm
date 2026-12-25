function workflow24(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing23 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion23Manifest");
 for(const[a,v]of[
 ["completion23","completion24"],["COMPLETION23","COMPLETION24"],["exact337","exact352"],["EXACT337","EXACT352"],["accepted337","accepted352"],["Reuse337","Reuse352"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==337','control["accepted_pairs"]==352'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion22 artifact","original partially successful completion23 artifact"],
 ["17813351885","17814918344"],["198315132","213179101"],["d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5","9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57"],
 [load("completion23Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
