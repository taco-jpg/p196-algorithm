function workflow28(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing27 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion27Manifest");
 for(const[a,v]of[
 ["completion27","completion28"],["COMPLETION27","COMPLETION28"],["exact394","exact417"],["EXACT394","EXACT417"],["accepted394","accepted417"],["Reuse394","Reuse417"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==394','control["accepted_pairs"]==417'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion26 artifact","original partially successful completion27 artifact"],
 ["17822782833","17825720970"],["275462570","302139741"],["7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0","23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4"],
 [load("completion27Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
