(function finishNative642(i,H){
 const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),files=cl(i.stage1.files),plan=i.stage1.plan,old=i.old;
 Object.assign(files,i.transformed.output);
 files["runtime_provider_metadata.json"]=j({schema:"p196-native642-existing-runtime-transport/v1",runtime:plan.runtime,restoration_source:H.id(files["restore_runtime36.py"]),installer:H.id(files["install_runtime36.py"]),historical_downloader:H.id(files["historical_inventory_downloader.py"]),runtime_provider:"original641",additional_runtime_downloads:0,tool_execution_during_restoration:false,resources:plan.resources,native_resource_changes:false});
 files["README.md"]="# Native642: exact remaining22 original targets\n\n"+
 "Inactive source/control packet. Root owns candidate construction, activation and original intake.\n\n"+
 "The frozen base is c27e7bb1360b11ded1d9ca5ad0d8d30e17bcc660, with71 literal inherited workflows. Its actual research tree does not contain the separately executed641 workflow; only the new642 workflow is proposed, giving72. Accepted671 authority is the same immutable publication.\n\n"+
 "The cohort has22 targets,237 theorem bodies,141 exact fully qualified audits and461805 source bytes. LateRepeated6c42 is first; original641 positions6..26 are literal. The four admitted prefix modules668..671 are copied as accepted inputs and never rebuilt or replayed.\n\n"+
 "The separately sealed original641 provider restores337 accepted source/object pairs and the same560416578-byte runtime ZIP. The old333 use the retained original641 provider root; the four new accepted outputs use original641 native staging. All original console endpoints remain closed. Archive-member prefixes, CRCs and raw archive modes remain unobserved until the future authorized copy.\n\n"+
 "The sealed provider closure modules array is exposed under the inherited harness pairs key. Its30 input rows are retained with four exact script/specification/consumer/manifest pins, plus the inherited Python-AST list. These are explicit metadata adapters, with no provider or verifier change.\n\n"+
 "Only the exact newly downloaded enclosing ZIP p196_native642_original641_copy337/P196_Original641_52072994172.zip is excluded from upload. Selected proofs, copied runtime, manifests, receipts, controls and partial evidence remain.\n\n"+
 "The strict original-result verifier, trusted builder, runtime installer and all8GiB/1200s/4M-heartbeat/one-CPU/thread and memory/tmpfs/disk gates remain literal. No compile, replay, provider or executor action was performed by the author.\n\n"+
 "Full Root212 repair and Cap5959 predecessor reports are retained. The current provider and final controls require independent peer adoption plus Root's exact candidate/trigger checks before execution. Static review establishes neither compilation nor measured resource improvement nor acceptance. Accepted161 and newer mathematical branches remain outside this fixed scope.\n";
 const runtimePaths=Object.keys(files).filter(p=>!["controls_manifest.json","workflow.template.yml.txt"].includes(p)).sort();
 const manifest={schema:"p196-native642-runtime-controls-manifest/v1",status:"INACTIVE_FIXED22_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",files:runtimePaths.map(path=>({path,sha256:H.id(files[path]).sha256,bytes:H.id(files[path]).bytes})),python_asts:cl(JSON.parse(old["controls_manifest.json"]).python_asts),provider_input_manifests:["provider_inputs/original641.json"],upload_only_exclusions:cl(plan.upload_only_exclusions),compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
 files["controls_manifest.json"]=j(manifest);
 const changes=[
 ["native641-six-zero-leading-runtime-controls-20261223","native642-late-repeated-runtime-controls-20261223"],
 ["fixed26","fixed22"],["native641","native642"],["repair641","repair642"],
 ["six-zero-leading","late-repeated"],["six_zero_leading","late_repeated"],
 ["original640","original641"],["Original640","Original641"],["selected333","selected337"],["copy333","copy337"],["copy640","copy641"],["exact333","exact337"],["Run26","Run22"],["52065174363","52072994172"],
 [H.id(old["controls_manifest.json"]).sha256,H.id(files["controls_manifest.json"]).sha256]];
 let workflow=old["workflow.template.yml.txt"];const stages=[];
 for(const [from,to] of changes){const positions=[];let at=0;while((at=workflow.indexOf(from,at))>=0){positions.push(at);at+=from.length;}if(!positions.length)throw Error("Absent workflow replacement "+from);
 let next="",last=0;const after_positions=[];for(const p of positions){next+=workflow.slice(last,p);after_positions.push(next.length);next+=to;last=p+from.length;}next+=workflow.slice(last);
 stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});workflow=next;}
 let inverse=workflow;for(const s of stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){if(inverse.slice(p,p+s.replacement.length)!==s.replacement)throw Error("Workflow inverse anchor");inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);}
 if(inverse!==old["workflow.template.yml.txt"])throw Error("Whole workflow inverse");
 files["workflow.template.yml.txt"]=workflow;
 return {files,manifest,workflow_stages:stages,whole_workflow_inverse:true,runtime_manifest_paths:runtimePaths,provider_input_count:JSON.parse(files["provider_inputs/original641.json"]).files.length};
})