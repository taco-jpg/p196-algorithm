
const H=Function(load("native635_helpers_code")+load("native635_reconstruction_helpers")+";return {identity,need,literalMap,integerMap,lineInverse};")();
const oldPlan=JSON.parse(load("native635_baseline_plan"));
const mapping={
 [H.identity(load("native635_baseline_plan")).sha256]:"d68865a44cd9101c228c4312f67dd2f9cd3e8aed719e6213961f840f441a95fa",
 [oldPlan.authority.core_sha256]:H.identity(load("native635_baseline_core648")).sha256,
 "native634":"native635","original633":"original634","Original633":"Original634","ORIGINAL633":"ORIGINAL634",
 "copy633":"copy634","core645":"core648","selected310":"selected313","Selected310":"Selected313","SELECTED310":"SELECTED313",
 "all310_and8":"all313_and5","all310":"all313","Exact8":"Exact5","exact8":"exact5",
 "Incomplete8":"Incomplete5","PASS_8":"PASS_5","run8":"run5","targets and39":"targets and30"
};
const numberMap={645:648,310:313,39:30,620:626,226184290:227523964,17941749672:17944036992};
const context={
 'len(targets) == 8':'len(targets) == 5',
 'len({t["module"] for t in targets}) == 8':'len({t["module"] for t in targets}) == 5',
 '"new_target_count": 8':'"new_target_count": 5',
 'report["builder_call_attempts"] == 8':'report["builder_call_attempts"] == 5'
};
const results={};
for(const name of["harness","runtime"]){let old=load("native635_baseline_"+name),s=old;if(name==="harness")for(const[a,b]of Object.entries(context)){H.need(s.includes(a),"Context "+a);s=s.split(a).join(b);}s=H.integerMap(H.literalMap(s,mapping),numberMap);results[name]={text:s,delta:H.lineInverse(old,s),pin:H.identity(s)};store("native635_reconstructed_"+name+"_prior_metadata",s);}
H.need(results.harness.pin.sha256==="fa1fc5374b468adee3ddaa8c0108086aeabbfb3525ba6bc849a06a65405aaab5","Harness pin "+JSON.stringify(results.harness.pin));
H.need(results.runtime.pin.sha256==="f6e6385eeb2b63eb95f31fc46d4fb183f9280b14bf1aea377030bbaed56880cc","Runtime pin "+JSON.stringify(results.runtime.pin));
store("native635_control_transforms_prior_metadata",{mapping,numberMap,context,harness:results.harness.delta,runtime:results.runtime.delta});
text(Object.fromEntries(Object.entries(results).map(([k,v])=>[k,{...v.pin,changed_lines:v.delta.edits.length,matched_prior_local:true}])));
