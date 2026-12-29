function build225Controls(base,setup,H){
 const pin=H.fingerprint,ops=[],wops=[],ip=pin(setup.files["ACCEPTED_OBJECT_IDENTITIES_52.json"]),targetRaw=JSON.stringify([setup.target],null,2);let r=base["HOSTED_RUNNER.py"],w=base["HOSTED_WORKFLOW.yml.txt"];
 function edit(kind,label,before,after,count){let s=kind==="r"?r:w;if(s.split(before).length-1!==count)throw Error("Preimage "+label);s=s.split(before).join(after);(kind==="r"?ops:wops).push({label,before,after,count});if(kind==="r")r=s;else w=s;}
 edit("r","current225_docstring",r.split("\n")[1],'"""Sole generic225 finite-zero core using33 original providers plus Root-admitted208,221 and223; no provider replay, repository build, ref write, or credential use."""',1);
 edit("r","scope_paths_schema","triple-nine-finite-run-core","fifteen-six-finite-zero-reduction-core",2);
 edit("r","packet225","hosted223","hosted225",1);
 edit("r","recorded52_pin",r.match(/^PHYSICAL_CUSTODY = .*[\r\n]+PHYSICAL_CUSTODY_GIT = .*$/m)[0],'PHYSICAL_CUSTODY = ('+ip.bytes+', "'+ip.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+ip.git_blob_sha1+'"',1);
 edit("r","selected36",r.slice(r.indexOf("SELECTED_PROVIDERS = "),r.indexOf("TARGETS = ")),"SELECTED_PROVIDERS = "+JSON.stringify(setup.selected)+"\n",1);
 edit("r","sole225_target",r.slice(r.indexOf("TARGETS = "),r.indexOf("STANDARD_PINS = ")),"TARGETS = "+targetRaw+"\n",1);
 for(const [label,b,a]of [
 ["recorded52","len(recorded) == 50 and len({row[\"module\"] for row in recorded}) == 50","len(recorded) == 52 and len({row[\"module\"] for row in recorded}) == 52"],
 ["selected36_guard","len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34","len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36"],
 ["carriers36","len(carriers) == 34 and len({row[\"module\"] for row in carriers}) == 34","len(carriers) == 36 and len({row[\"module\"] for row in carriers}) == 36"],
 ["restored36","len(self.provider_paths) == 34","len(self.provider_paths) == 36"],
 ["finalized36",'len(self.report["restored_accepted_objects"]) == 34','len(self.report["restored_accepted_objects"]) == 36'],
 ["authority36",'"accepted_modules": 34','"accepted_modules": 36']])edit("r",label,b,a,1);
 edit("r","scope_status","TRIPLE_NINE_FINITE_RUN_CORE","FIFTEEN_SIX_FINITE_ZERO_REDUCTION_CORE",2);
 edit("r","identity_filename52","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_52.json",1);
 edit("r","identity_label","Pinned historical49 identities plus208 custody","Pinned historical50 identities plus221 and223 custody",1);
 edit("r","actual_successor797_guard",'task["owner"] == "bowen" and task["agentNumber"] == 516 and','task["owner"] == "bowen" and task["agentNumber"] == 797 and',1);
 const rp=pin(r),oldrp=pin(base["HOSTED_RUNNER.py"]),oldip=pin(base["ACCEPTED_OBJECT_IDENTITIES_50.json"]);
 edit("w","workflow_name",w.split("\n")[0],"name: P196 sole fifteen-six finite-zero reduction with admitted parent reuse",1);
 edit("w","scope_paths","triple-nine-finite-run-core","fifteen-six-finite-zero-reduction-core",7);
 edit("w","packet225","hosted223","hosted225",2);
 edit("w","step_label","the sole triple-nine finite-run core","the sole fifteen-six finite-zero reduction core",1);
 edit("w","runner_sha",oldrp.sha256,rp.sha256,2);
 edit("w","identity_filename52","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_52.json",2);
 edit("w","identity_pin",'len(custody)=='+oldip.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldip.sha256+'"','len(custody)=='+ip.bytes+' and hashlib.sha256(custody).hexdigest()=="'+ip.sha256+'"',1);
 function apply(s,a,reverse){for(const x of reverse?[...a].reverse():a){const p=reverse?x.after:x.before,q=reverse?x.before:x.after;if(s.split(p).length-1!==x.count)throw Error("Inverse "+x.label);s=s.split(p).join(q);}return s;}
 if(apply(r,ops,true)!==base["HOSTED_RUNNER.py"]||apply(w,wops,true)!==base["HOSTED_WORKFLOW.yml.txt"])throw Error("Whole inverse");
 if(/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,"")))throw Error("Non-Python TARGETS token");
 return {runner:r,workflow:w,runner_operations:ops,workflow_operations:wops,runner_pin:rp,workflow_pin:pin(w)};
}