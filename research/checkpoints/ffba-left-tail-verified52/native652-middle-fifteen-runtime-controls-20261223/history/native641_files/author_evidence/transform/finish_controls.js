(function finishNative641(i,H) {
const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),files=cl(i.stage1.files),plan=i.stage1.plan,old=i.old;
Object.assign(files,i.transformed.output);
files["adopted_peers/leading_d0b314_root_COMPLETE_PEER_MAP.json"]=i.repairPeerMap;
files["runtime_provider_metadata.json"]=j({schema:"p196-native641-existing-runtime-transport/v1",runtime:plan.runtime,restoration_source:H.id(files["restore_runtime36.py"]),installer:H.id(files["install_runtime36.py"]),historical_downloader:H.id(files["historical_inventory_downloader.py"]),runtime_provider:"original640",additional_runtime_downloads:0,tool_execution_during_restoration:false,resources:plan.resources,native_resource_changes:false});
files["README.md"]="# Native641: exact remaining26 original targets\n\n"+
"Inactive source/control packet. Root owns candidate construction, activation and original intake.\n\n"+
"The frozen base is44556d6e47bb19d09c5fc9342bb044609b1ead0c, with71 literal inherited workflows. Its actual tree does not contain the separately executed640 workflow; only the new641 workflow is proposed, giving72. Accepted667 authority is the same immutable publication.\n\n"+
"The cohort has26 targets,284 theorem bodies,171 exact fully qualified audits and545395 source bytes. Leadingd0b314 is first; original640 positions14..38 are literal. The12 admitted prefix modules656..667 are copied as accepted inputs and never rebuilt or replayed.\n\n"+
"The separately sealed original640 provider restores333 accepted source/object pairs and the same560416578-byte runtime ZIP. All original console endpoints remain closed. Archive-member prefixes and CRCs remain unobserved until the future authorized copy.\n\n"+
"Only the exact newly downloaded enclosing ZIP p196_native641_original640_copy333/P196_Original640_52065174363.zip is excluded from upload. Selected proofs, copied runtime, manifests, receipts, controls and partial evidence remain.\n\n"+
"The strict original-result verifier, trusted builder, runtime installer and all8GiB/1200s/4M-heartbeat/one-CPU/thread and memory/tmpfs/disk gates remain literal. No compile, replay, provider or executor action was performed by the author.\n\n"+
"Full Root186 repair and Cap9920 predecessor reports are retained. Current provider and final controls require independent peer adoption plus Root's exact candidate/trigger checks before execution. Static review establishes neither compilation nor measured resource improvement nor acceptance.\n";
const runtimePaths=Object.keys(files).filter(p=>!["controls_manifest.json","workflow.template.yml.txt"].includes(p)).sort();
const manifest={schema:"p196-native641-runtime-controls-manifest/v1",status:"INACTIVE_FIXED26_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",files:runtimePaths.map(path=>({path,sha256:H.id(files[path]).sha256,bytes:H.id(files[path]).bytes})),python_asts:cl(JSON.parse(old["controls_manifest.json"]).python_asts),provider_input_manifests:["provider_inputs/original640.json"],upload_only_exclusions:cl(plan.upload_only_exclusions),compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
files["controls_manifest.json"]=j(manifest);
const changes=[
["native640-even-opening-remaining-runtime-controls-20261223","native641-six-zero-leading-runtime-controls-20261223"],
["fixed38","fixed26"],["native640","native641"],["repair640","repair641"],
["even-opening","six-zero-leading"],["even_opening","six_zero_leading"],
["original639","original640"],["Original639","Original640"],["selected321","selected333"],["copy321","copy333"],["copy639","copy640"],["exact321","exact333"],["Run38","Run26"],["52059354202","52065174363"],
[H.id(old["controls_manifest.json"]).sha256,H.id(files["controls_manifest.json"]).sha256]
];
let workflow=old["workflow.template.yml.txt"];const stages=[];
for(const [from,to] of changes){
 const positions=[];let at=0;while((at=workflow.indexOf(from,at))>=0){positions.push(at);at+=from.length;}
 if(!positions.length)throw Error("Absent workflow replacement "+from);
 let next="",last=0;const after_positions=[];for(const p of positions){next+=workflow.slice(last,p);after_positions.push(next.length);next+=to;last=p+from.length;}next+=workflow.slice(last);
 stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});workflow=next;
}
let inverse=workflow;for(const s of stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){
 if(inverse.slice(p,p+s.replacement.length)!==s.replacement)throw Error("Workflow inverse anchor");
 inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);
}
if(inverse!==old["workflow.template.yml.txt"])throw Error("Whole workflow inverse");
files["workflow.template.yml.txt"]=workflow;
return {files,manifest,workflow_stages:stages,whole_workflow_inverse:true,runtime_manifest_paths:runtimePaths,provider_input_count:JSON.parse(files["provider_inputs/original640.json"]).files.length};
})