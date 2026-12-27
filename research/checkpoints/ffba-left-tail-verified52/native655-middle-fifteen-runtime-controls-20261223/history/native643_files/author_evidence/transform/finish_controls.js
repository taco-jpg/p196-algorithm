(function finishNative643(i,H){
const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),files=cl(i.stage.files),plan=i.stage.plan,old=i.old;
Object.assign(files,i.transformed.output);
files["runtime_provider_metadata.json"]=j({schema:"p196-native643-existing-runtime-transport/v1",runtime:plan.runtime,restoration_source:H.id(files["restore_runtime36.py"]),installer:H.id(files["install_runtime36.py"]),historical_downloader:H.id(files["historical_inventory_downloader.py"]),runtime_provider:"original642",additional_runtime_downloads:0,tool_execution_during_restoration:false,resources:plan.resources,native_resource_changes:false});
files["README.md"]="# Native643: exact remaining20 original targets\n\n"+
"Inactive source/control packet. Root owns candidate construction, activation and original intake.\n\n"+
"The frozen base is 9cc6e532dcafb796ce0f658ef035b9c163963255, tree a71547ad5bcde32ec16672a639db648bdb8ad02e. Its actual research tree has71 inherited workflows; the proposed643 workflow would give72. Accepted673 authority is the same immutable publication.\n\n"+
"Original642 positions3..22 give20 targets,204 theorem bodies,128 unchanged fully qualified audits and409224 source bytes. Eight explicit aligned qualifications in five sources are reviewed by the complete Tail357 peer. The other15 source records are literal. Accepted672/673 and all other accepted inputs are never rebuilt or replayed.\n\n"+
"The sealed original642 provider copies339 exact source/object pairs and the same560416578-byte runtime ZIP. Old337 use the retained provider input root; new2 use original642 native staging. Archive prefixes, CRCs and raw modes remain unobserved until the future authorized copy. Original642 console is permanently closed after one acquisition.\n\n"+
"The sealed provider pairs array is retained under the inherited harness pairs key. All33 sealed provider input rows plus four exact script/spec/consumer/manifest pins are checked. The existing Python-AST path list is retained. No provider or verifier code is changed by these metadata adapters.\n\n"+
"Only p196_native643_original642_copy339/P196_Original642_52079273754.zip is excluded from upload. All selected proofs, saved runtime ZIP, receipts, controls and partial original evidence remain.\n\n"+
"The strict original-result verifier, trusted builder, installer,8GiB/1200s/4M-heartbeat/one-CPU/thread limits and all memory/tmpfs/disk guards remain literal. The complete predecessor is reconstructible through the positional executable inverse and retained file bank.\n\n"+
"Full Tail357 source, Cap9210 predecessor-control and Cap12436 predecessor-provider reviews are adopted without repeating proof or runtime execution. The current provider/control peers and Root's actual candidate/trigger gate are required before activation. Static review makes no compilation, performance, acceptance or whole-return claim. Accepted161 and newer mathematical sources are outside this fixed cohort.\n";
const paths=Object.keys(files).filter(p=>!["controls_manifest.json","workflow.template.yml.txt"].includes(p)).sort();
const manifest={schema:"p196-native643-runtime-controls-manifest/v1",status:"INACTIVE_FIXED20_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",files:paths.map(path=>({path,sha256:H.id(files[path]).sha256,bytes:H.id(files[path]).bytes})),python_asts:cl(JSON.parse(old["controls_manifest.json"]).python_asts),provider_input_manifests:["provider_inputs/original642.json"],upload_only_exclusions:cl(plan.upload_only_exclusions),compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
files["controls_manifest.json"]=j(manifest);
const changes=[
["native642-late-repeated-runtime-controls-20261223","native643-qualified-aligned-runtime-controls-20261223"],
["fixed22","fixed20"],["native642","native643"],["repair642","repair643"],
["late-repeated","qualified-aligned"],["late_repeated","qualified_aligned"],
["original641","original642"],["Original641","Original642"],["selected337","selected339"],["copy337","copy339"],["copy641","copy642"],["exact337","exact339"],["Run22","Run20"],["52072994172","52079273754"],
[H.id(old["controls_manifest.json"]).sha256,H.id(files["controls_manifest.json"]).sha256]];
let w=old["workflow.template.yml.txt"];const stages=[];
for(const[from,to]of changes){const positions=[];let at=0;while((at=w.indexOf(from,at))>=0){positions.push(at);at+=from.length;}if(!positions.length)throw Error("Absent workflow replacement "+from);let next="",last=0;const after_positions=[];for(const p of positions){next+=w.slice(last,p);after_positions.push(next.length);next+=to;last=p+from.length;}next+=w.slice(last);stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});w=next;}
let inv=w;for(const s of stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){if(inv.slice(p,p+s.replacement.length)!==s.replacement)throw Error("Workflow inverse anchor");inv=inv.slice(0,p)+s.old+inv.slice(p+s.replacement.length);}
if(inv!==old["workflow.template.yml.txt"])throw Error("Whole workflow inverse");
files["workflow.template.yml.txt"]=w;
return{files,manifest,workflow_stages:stages,whole_workflow_inverse:true,runtime_manifest_paths:paths,provider_input_count:JSON.parse(files["provider_inputs/original642.json"]).files.length};
})