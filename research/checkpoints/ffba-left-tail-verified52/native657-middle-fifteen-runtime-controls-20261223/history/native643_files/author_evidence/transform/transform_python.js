(function transformNative643(stage,old,H){
 const output={},executable_stages={};
 function apply(path,replacements){let text=old[path];const stages=[];
 for(const [from,to] of replacements){const before=text,positions=[];let at=0;
 while((at=before.indexOf(from,at))>=0){positions.push(at);at+=from.length;}
 if(!positions.length)throw Error("Absent exact replacement "+path+" "+from);
 let next="",last=0;const after_positions=[];
 for(const p of positions){next+=before.slice(last,p);after_positions.push(next.length);next+=to;last=p+from.length;}
 next+=before.slice(last);stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});text=next;}
 let inverse=text;for(const s of stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){
 if(inverse.slice(p,p+s.replacement.length)!==s.replacement)throw Error("Inverse anchor "+path);
 inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);}
 if(inverse!==old[path])throw Error("Whole inverse "+path);
 output[path]=text;executable_stages[path]={before:H.id(old[path]),after:H.id(text),stages,inverse_exact:true};}
 const oldPlanSha=H.id(old["target_plan.json"]).sha256,newPlanSha=H.id(stage.files["target_plan.json"]).sha256;
 apply("run_new_targets.py",[
 [oldPlanSha,newPlanSha],
 ['CORE_SHA = "75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de"','CORE_SHA = "cdf771a524b75316baa826b7a23ecb2c70cda3a826c41c3ae9766aac79393d80"'],
 ["run22","run20"],["original641","original642"],["Original641","Original642"],["ORIGINAL641_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL642_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["selected337","selected339"],["Selected337","Selected339"],["SELECTED337","SELECTED339"],
 [" == 337"," == 339"],['": 337','": 339'],[" == 671"," == 673"],['": 671','": 673'],
 [" == 22"," == 20"],['": 22','": 20'],[" == 141"," == 128"],['": 141','": 128'],
 ["Exact22 targets and141 audits required","Exact20 targets and128 audits required"],
 ["exact22-target","exact20-target"],["p196-native642-","p196-native643-"],
 [" == 261115540"," == 265746537"],[" == 674"," == 678"],
 ["Incomplete22-target","Incomplete20-target"],["PASS_22_NEW_TARGET","PASS_20_NEW_TARGET"],
 ["all337_provider","all339_provider"],["all337_and22_sources","all339_and20_sources"],
 ["copy641-work","copy642-work"],["args.copy641_work","args.copy642_work"]
 ]);
 apply("restore_runtime36.py",[
 [oldPlanSha,newPlanSha],["p196-native642-","p196-native643-"],
 [" == 671"," == 673"],["accepted_catalog_unchanged=671","accepted_catalog_unchanged=673"],
 ["original641","original642"],["selected337","selected339"],
 ["ORIGINAL641_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL642_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["17961227578","17963728668"],["copy641-work","copy642-work"],["args.copy641_work","args.copy642_work"]
 ]);
 apply("validate_static.py",[["p196-native642-","p196-native643-"],["original641","original642"],["selected337","selected339"]]);
 return {output,executable_stages,whole_inverse:true};
})