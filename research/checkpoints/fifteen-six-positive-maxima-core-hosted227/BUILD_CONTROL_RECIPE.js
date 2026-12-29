function build227Controls(baseline,target,scope,providers,fingerprint) {
 const groups={runner:[],workflow:[]};
 function change(text,part,label,before,after,expected){
  if(before===after||before.length===0)throw Error("Empty delta "+label);
  const count=text.split(before).length-1;if(count!==expected)throw Error("Wrong occurrence "+label+"="+count);
  const offsets=[];let at=0;while((at=text.indexOf(before,at))>=0){offsets.push(at);at+=before.length;}
  const next=text.split(before).join(after);
  groups[part].push({label,occurrences:count,before,after,offsets_before:offsets,whole_before:fingerprint(text),whole_after:fingerprint(next)});
  return next;
 }
 function py(x,depth=0){
  if(x===null)return "None";if(x===true)return "True";if(x===false)return "False";
  if(typeof x==="string"||typeof x==="number")return JSON.stringify(x);
  const pad="  ".repeat(depth),inner="  ".repeat(depth+1);
  if(Array.isArray(x))return x.length?"[\n"+x.map(v=>inner+py(v,depth+1)).join(",\n")+"\n"+pad+"]":"[]";
  return Object.keys(x).length?"{\n"+Object.entries(x).map(([k,v])=>inner+JSON.stringify(k)+": "+py(v,depth+1)).join(",\n")+"\n"+pad+"}":"{}";
 }
 const identity=fingerprint(providers.identity),oldIdentity=fingerprint(baseline["ACCEPTED_OBJECT_IDENTITIES_50.json"]);
 let r=baseline["HOSTED_RUNNER.py"];
 r=change(r,"runner","scope_docstring",'"""Sole generic221 core using33 original providers plus Root-admitted208; no provider replay, repository build, ref write, or credential use."""','"""Sole generic227 positive-maxima core using33 original providers plus accepted208 and221; no provider replay, repository build, ref write, or credential use."""',1);
 r=change(r,"runner","packet_root",'PACKET = "research/checkpoints/fifteen-six-reduction-core-hosted221"','PACKET = "'+scope.root+'"',1);
 r=change(r,"runner","historical51_identity_pins",
  'PHYSICAL_CUSTODY = ('+oldIdentity.bytes+', "'+oldIdentity.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+oldIdentity.git_blob_sha1+'"',
  'PHYSICAL_CUSTODY = ('+identity.bytes+', "'+identity.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+identity.git_blob_sha1+'"',1);
 const oldSelected=r.slice(r.indexOf("SELECTED_PROVIDERS = "),r.indexOf("TARGETS = "));
 r=change(r,"runner","exact_source_derived35_provider_selection",oldSelected,"SELECTED_PROVIDERS = "+py(providers.selected)+"\n",1);
 const oldTargets=r.slice(r.indexOf("TARGETS = "),r.indexOf("STANDARD_PINS = "));
 r=change(r,"runner","sole_generic18_full18_query_contract",oldTargets,"TARGETS = "+py([target])+"\n",1);
 r=change(r,"runner","historical_identity_count",'len(recorded) == 50 and len({row["module"] for row in recorded}) == 50','len(recorded) == 51 and len({row["module"] for row in recorded}) == 51',1);
 r=change(r,"runner","selected_count","len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34","len(SELECTED_PROVIDERS) == 35 and len(set(SELECTED_PROVIDERS)) == 35",1);
 r=change(r,"runner","carrier_count",'len(carriers) == 34 and len({row["module"] for row in carriers}) == 34','len(carriers) == 35 and len({row["module"] for row in carriers}) == 35',1);
 r=change(r,"runner","restored_count","len(self.provider_paths) == 34","len(self.provider_paths) == 35",1);
 r=change(r,"runner","final_restoration_count",'len(self.report["restored_accepted_objects"]) == 34','len(self.report["restored_accepted_objects"]) == 35',1);
 r=change(r,"runner","authority_provider_count",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 34','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 35',1);
 r=change(r,"runner","result_schema",'"p196-fifteen-six-reduction-core-hosted-native-result-v1"',JSON.stringify(scope.schema),1);
 r=change(r,"runner","success_status",'"PASS_FIFTEEN_SIX_REDUCTION_CORE"',JSON.stringify(scope.pass_status),1);
 r=change(r,"runner","authority_status",'"ROOT_APPROVED_FIFTEEN_SIX_REDUCTION_CORE_ACCEPTED_OBJECTS_ONLY"',JSON.stringify(scope.authority_status),1);
 r=change(r,"runner","actual_recovered_Root797_guard",'task["agentNumber"] == 516','task["agentNumber"] == 797',1);
 r=change(r,"runner","historical_identity_filename","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_51.json",1);
 let w=baseline["HOSTED_WORKFLOW.yml.txt"];
 w=change(w,"workflow","workflow_name","name: P196 sole fifteen-six reduction core with admitted parent reuse","name: P196 sole fifteen-six positive maxima core with admitted parent reuse",1);
 w=change(w,"workflow","isolated_scope_paths","fifteen-six-reduction","fifteen-six-positive-maxima",w.split("fifteen-six-reduction").length-1);
 w=change(w,"workflow","working_scope227","fifteen-six-positive-maxima-core-hosted221","fifteen-six-positive-maxima-core-hosted227",2);
 w=change(w,"workflow","workflow_step_name","Verify the exact activated runner and the sole fifteen-six core","Verify the exact activated runner and the sole positive-maxima core",1);
 w=change(w,"workflow","current_runner_pin",fingerprint(baseline["HOSTED_RUNNER.py"]).sha256,fingerprint(r).sha256,2);
 w=change(w,"workflow","historical51_identity_filename","ACCEPTED_OBJECT_IDENTITIES_50.json","ACCEPTED_OBJECT_IDENTITIES_51.json",2);
 w=change(w,"workflow","historical51_identity_binding",
  'assert len(custody)=='+oldIdentity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldIdentity.sha256+'"',
  'assert len(custody)=='+identity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+identity.sha256+'"',1);
 function reverse(text,ops){for(const op of [...ops].reverse()){if(text.split(op.after).length-1!==op.occurrences)throw Error("Wrong inverse "+op.label);text=text.split(op.after).join(op.before);}return text;}
 if(reverse(r,groups.runner)!==baseline["HOSTED_RUNNER.py"]||reverse(w,groups.workflow)!==baseline["HOSTED_WORKFLOW.yml.txt"])throw Error("Whole executed221 inverse failed");
 return {runner:r,workflow:w,groups,runner_pin:fingerprint(r),workflow_pin:fingerprint(w),baseline_runner:fingerprint(baseline["HOSTED_RUNNER.py"]),baseline_workflow:fingerprint(baseline["HOSTED_WORKFLOW.yml.txt"]),complete_inverses_pass:true};
}