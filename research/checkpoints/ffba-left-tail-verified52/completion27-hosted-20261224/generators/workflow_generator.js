function workflow27(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing26 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion26Manifest");
 for(const[a,v]of[
 ["completion26","completion27"],["COMPLETION26","COMPLETION27"],["exact380","exact394"],["EXACT380","EXACT394"],["accepted380","accepted394"],["Reuse380","Reuse394"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==380','control["accepted_pairs"]==394'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion25 artifact","original partially successful completion26 artifact"],
 ["17820976277","17822782833"],["249564181","275462570"],["a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c","7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0"],
 [load("completion26Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 return s;
}
