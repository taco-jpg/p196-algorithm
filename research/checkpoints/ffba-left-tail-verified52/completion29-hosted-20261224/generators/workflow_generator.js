function workflow29(old,manifestSha,m){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing27 workflow "+a);s=s.split(a).join(String(v));};const om=load("completion28Manifest");
 for(const[a,v]of[
 ["completion28","completion29"],["COMPLETION28","COMPLETION29"],["exact417","exact426"],["EXACT417","EXACT426"],["accepted417","accepted426"],["Reuse417","Reuse426"],
 ["exact"+om.new_module_count+" source cohort","exact"+m.new_module_count+" source cohort"],
 ['control["accepted_pairs"]==417','control["accepted_pairs"]==426'],
 ['control["new_modules"]=='+om.new_module_count+' and control["new_endpoint_audits"]=='+om.endpoint_audit_count,'control["new_modules"]=='+m.new_module_count+' and control["new_endpoint_audits"]=='+m.endpoint_audit_count],
 ["Verify"+om.new_module_count+" new modules and"+om.endpoint_audit_count+" endpoints","Verify"+m.new_module_count+" new modules and"+m.endpoint_audit_count+" endpoints"],
 ["original partially successful completion27 artifact","original partially successful completion28 artifact"],
 ["17825720970","17829385052"],["302139741","318175091"],["23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4","224badd4a773be611bf7d0df5fcad23995c3bfc94427053f8ea0077ca59a2458"],
 [load("completion28Candidate").review.control_manifest_sha256,manifestSha]
 ])rep(a,v);
 const installer='curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none';
 const replacement='curl --fail --show-error --silent --location --retry 4 --retry-delay 2 --retry-max-time 90 --connect-timeout 15 --max-time 60 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh --output "$RUNNER_TEMP/ffba_elan_init.sh"\n          sh "$RUNNER_TEMP/ffba_elan_init.sh" -y --default-toolchain none';
 if(s.includes(installer))s=s.replace(installer,replacement);
 else throw Error("Expected original installer");
 return s;
}
