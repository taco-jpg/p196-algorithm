function build224Controls(base,setup,H){
 const pin=H.fingerprint,ops=[],wops=[],ip=pin(setup.files["ACCEPTED_OBJECT_IDENTITIES_50.json"]),targetRaw=JSON.stringify([setup.target],null,2);let r=base["HOSTED_RUNNER.py"],w=base["HOSTED_WORKFLOW.yml.txt"];
 function edit(kind,label,before,after,count){let s=kind==="r"?r:w;if(s.split(before).length-1!==count)throw Error("Preimage "+label);s=s.split(before).join(after);(kind==="r"?ops:wops).push({label,before,after,count});if(kind==="r")r=s;else w=s;}
 edit("r","current224_docstring",r.split("\n")[1],'"""Sole generic224 high-matched-return core using46 original providers plus admitted207 and222; no provider replay, repository build, ref write, or credential use."""',1);
 edit("r","scope_paths_schema","fifteen-thirteen-matched-advance-core","thirteen-high-matched-return-core",2);
 edit("r","packet224","hosted222","hosted224",1);
 edit("r","recorded50_pin",r.match(/^PHYSICAL_CUSTODY = .*[\r\n]+PHYSICAL_CUSTODY_GIT = .*$/m)[0],'PHYSICAL_CUSTODY = ('+ip.bytes+', "'+ip.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+ip.git_blob_sha1+'"',1);
 edit("r","selected48",r.slice(r.indexOf("SELECTED_PROVIDERS = "),r.indexOf("TARGETS = ")),"SELECTED_PROVIDERS = "+JSON.stringify(setup.selected,null,2)+"\n",1);
 edit("r","sole224_target",r.slice(r.indexOf("TARGETS = "),r.indexOf("STANDARD_PINS = ")),"TARGETS = "+targetRaw+"\n",1);
 for(const[label,b,a]of [
 ["recorded50",'len(recorded) == 49 and len({row["module"] for row in recorded}) == 49','len(recorded) == 50 and len({row["module"] for row in recorded}) == 50'],
 ["selected48_guard","len(SELECTED_PROVIDERS) == 47 and len(set(SELECTED_PROVIDERS)) == 47","len(SELECTED_PROVIDERS) == 48 and len(set(SELECTED_PROVIDERS)) == 48"],
 ["carriers48",'len(carriers) == 47 and len({row["module"] for row in carriers}) == 47','len(carriers) == 48 and len({row["module"] for row in carriers}) == 48'],
 ["restored48","len(self.provider_paths) == 47","len(self.provider_paths) == 48"],
 ["finalized48",'len(self.report["restored_accepted_objects"]) == 47','len(self.report["restored_accepted_objects"]) == 48'],
 ["authority48",'"accepted_modules": 47','"accepted_modules": 48']])edit("r",label,b,a,1);
 edit("r","scope_status","FIFTEEN_THIRTEEN_MATCHED_ADVANCE_CORE","THIRTEEN_HIGH_MATCHED_RETURN_CORE",2);
 edit("r","identity_filename50","ACCEPTED_OBJECT_IDENTITIES_49.json","ACCEPTED_OBJECT_IDENTITIES_50.json",1);
 edit("r","identity_label","Pinned original identities plus207 custody","Pinned original identities plus207 and222 custody",1);
 edit("r","actual_successor797_guard",'task["owner"] == "bowen" and task["agentNumber"] == 516 and','task["owner"] == "bowen" and task["agentNumber"] == 797 and',1);
 const rp=pin(r),oldrp=pin(base["HOSTED_RUNNER.py"]),oldip=pin(base["ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 edit("w","workflow_name",w.split("\n")[0],"name: P196 sole thirteen-high matched return with admitted parent reuse",1);
 edit("w","scope_paths","fifteen-thirteen-matched-advance-core","thirteen-high-matched-return-core",7);
 edit("w","packet224","hosted222","hosted224",2);
 edit("w","step_label","the sole fifteen-thirteen core","the sole thirteen-high matched-return core",1);
 edit("w","runner_sha",oldrp.sha256,rp.sha256,2);
 edit("w","identity_filename50","ACCEPTED_OBJECT_IDENTITIES_49.json","ACCEPTED_OBJECT_IDENTITIES_50.json",2);
 edit("w","identity_pin",'len(custody)=='+oldip.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldip.sha256+'"','len(custody)=='+ip.bytes+' and hashlib.sha256(custody).hexdigest()=="'+ip.sha256+'"',1);
 function apply(s,a,reverse){for(const x of reverse?[...a].reverse():a){const p=reverse?x.after:x.before,q=reverse?x.before:x.after;if(s.split(p).length-1!==x.count)throw Error("Inverse "+x.label);s=s.split(p).join(q);}return s;}
 if(apply(r,ops,true)!==base["HOSTED_RUNNER.py"]||apply(w,wops,true)!==base["HOSTED_WORKFLOW.yml.txt"])throw Error("Whole inverse");
 if(/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,"")))throw Error("Non-Python TARGETS token");
 return{runner:r,workflow:w,runner_operations:ops,workflow_operations:wops,runner_pin:rp,workflow_pin:pin(w)};
}