(function transformNative642(stage,old,H){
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
 ['CORE_SHA = "9cdf11268859e344fa99f6e7b89cf9012d6b236307306a8f8a74ee5a3f96f4a9"','CORE_SHA = "75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de"'],
 ["run26","run22"],["original640","original641"],["Original640","Original641"],["ORIGINAL640_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL641_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["selected333","selected337"],["Selected333","Selected337"],["SELECTED333","SELECTED337"],
 [" == 333"," == 337"],['": 333','": 337'],[" == 667"," == 671"],['": 667','": 671'],
 [" == 26"," == 22"],['": 26','": 22'],[" == 171"," == 141"],['": 171','": 141'],
 ["Exact26 targets and171 audits required","Exact22 targets and141 audits required"],
 ["exact26-target","exact22-target"],["p196-native641-","p196-native642-"],
 [" == 251339271"," == 261115540"],[" == 666"," == 674"],
 ["Incomplete26-target","Incomplete22-target"],["PASS_26_NEW_TARGET","PASS_22_NEW_TARGET"],
 ["all333_provider","all337_provider"],["all333_and26_sources","all337_and22_sources"],
 ["copy640-work","copy641-work"],["args.copy640_work","args.copy641_work"]
 ]);
 apply("restore_runtime36.py",[
 [oldPlanSha,newPlanSha],["p196-native641-","p196-native642-"],
 [" == 667"," == 671"],["accepted_catalog_unchanged=667","accepted_catalog_unchanged=671"],
 ["original640","original641"],["selected333","selected337"],
 ["ORIGINAL640_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL641_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["17957729184","17961227578"],["copy640-work","copy641-work"],["args.copy640_work","args.copy641_work"]
 ]);
 apply("validate_static.py",[["p196-native641-","p196-native642-"],["original640","original641"],["selected333","selected337"]]);
 return {output,executable_stages,whole_inverse:true};
})