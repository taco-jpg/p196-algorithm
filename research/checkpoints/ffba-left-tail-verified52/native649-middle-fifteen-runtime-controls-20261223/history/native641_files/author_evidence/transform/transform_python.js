(function transformNative641(stage,old,H) {
const outputs={},allStages={};
function apply(path,replacements){
 let text=old[path];const stages=[];
 for(const [from,to] of replacements){
  const before=text,positions=[];let at=0;while((at=before.indexOf(from,at))>=0){positions.push(at);at+=from.length;}
  if(!positions.length)throw Error("Absent exact replacement "+path+" "+from);
  let next="",last=0;const after_positions=[];
  for(const p of positions){next+=before.slice(last,p);after_positions.push(next.length);next+=to;last=p+from.length;}
  next+=before.slice(last);stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});text=next;
 }
 let inverse=text;
 for(const s of stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){
  if(inverse.slice(p,p+s.replacement.length)!==s.replacement)throw Error("Inverse anchor "+path);
  inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);
 }
 if(inverse!==old[path])throw Error("Whole inverse "+path);
 outputs[path]=text;allStages[path]={before:H.id(old[path]),after:H.id(text),stages,inverse_exact:true};
}
const oldPlanSha=H.id(old["target_plan.json"]).sha256,newPlanSha=H.id(stage.files["target_plan.json"]).sha256;
apply("run_new_targets.py",[
 [oldPlanSha,newPlanSha],
 ["CORE_SHA = \"fb12b2426194e3acd582ffbdf53dde524badb3cda09d8e21db46153ae7318e90\"","CORE_SHA = \"9cdf11268859e344fa99f6e7b89cf9012d6b236307306a8f8a74ee5a3f96f4a9\""],
 ["run38","run26"],["original639","original640"],["Original639","Original640"],["ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL640_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["selected321","selected333"],["Selected321","Selected333"],["SELECTED321","SELECTED333"],
 [" == 321"," == 333"],['": 321','": 333'],[" == 655"," == 667"],['": 655','": 667'],
 [" == 38"," == 26"],['": 38','": 26'],[" == 235"," == 171"],['": 235','": 171'],
 ["Exact38 targets and235 audits required","Exact26 targets and171 audits required"],
 ["exact38-target","exact26-target"],["p196-native640-","p196-native641-"],
 [" == 237176409"," == 251339271"],[" == 642"," == 666"],
 ["Incomplete38-target","Incomplete26-target"],["PASS_38_NEW_TARGET","PASS_26_NEW_TARGET"],
 ["all321_provider","all333_provider"],["all321_and38_sources","all333_and26_sources"],
 ["copy639-work","copy640-work"],["args.copy639_work","args.copy640_work"]
]);
apply("restore_runtime36.py",[
 [oldPlanSha,newPlanSha],["p196-native640-","p196-native641-"],
 [" == 655"," == 667"],["accepted_catalog_unchanged=655","accepted_catalog_unchanged=667"],
 ["original639","original640"],["selected321","selected333"],
 ["ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL640_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["17955377833","17957729184"],["copy639-work","copy640-work"],["args.copy639_work","args.copy640_work"]
]);
apply("validate_static.py",[
 ["p196-native640-","p196-native641-"],["original639","original640"],["selected321","selected333"]
]);
return {output:outputs,executable_stages:allStages,whole_inverse:true};
})