
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed"),files=load("UniversalPayloadPrecheck"),spec=JSON.parse(files["input.json"]);
const report={schema:"p196-r91-"+cfg.slug+"-author-static-checks-v1",status:"AUTHOR_STATIC_CHECKS_PASS",checks:[],method:"Pure JavaScript text, byte, hash, descriptor, original-context and structural checks. No generated Python, Lean, checker or native execution.",python_ast_parser_executions:0,generated_controller_executions:0,source_compile_executions:0,old_native_executions:0,ref_mutations:0};
function A(ok,name){if(!ok)throw Error("Static check failed: "+name);report.checks.push({name,passed:true});}
function E(a,b,name){A(canon(a)===canon(b),name);}
function reverse(source,recipe,label){let out=source;for(const item of [...recipe].reverse()){A(out.split(item.to).length-1===item.count,label+" inverse cardinality "+item.label);out=out.split(item.to).join(item.from);}return out;}
for(const[key,baseName,current]of [
 ["UniversalPrepare","prepare_packet.py",files["prepare_packet.py"]],
 ["UniversalDriver","q1127161716_exit_centers_gate.py",files[cfg.driver]],
 ["UniversalPublisher","publish_evidence.py",files["publish_evidence.py"]],
 ["UniversalWorkflowTemplate","workflow.template.yml",files["workflow.template.yml"]]
]){
 const built=load(key);E(current,built.source,key+" current bytes");
 let reconstructed=base.files[baseName];
 for(const[rindex,item]of built.recipe.entries()){
  A(reconstructed.split(item.from).length-1===item.count,key+" recipe "+rindex+" cardinality");
  reconstructed=reconstructed.split(item.from).join(item.to);
 }
 E(reconstructed,current,key+" complete forward reconstruction");
 E(reverse(current,built.recipe,key),base.files[baseName],key+" exact inverse");
}
for(const[key,file]of [["UniversalCenterAdapter","adapters/restore_center_batch_acceptances.py.txt"],["UniversalPhaseAdapter","adapters/restore_phase5_core_acceptance.py.txt"]]){
 const built=load(key);E(files[file],built.source,key+" current bytes");
 let reconstructed=base.files["adapters/restore_nine_tail_acceptance.py.txt"];
 for(const[rindex,item]of built.recipe.entries()){
  A(reconstructed.split(item.from).length-1===item.count,key+" recipe "+rindex+" cardinality");
  reconstructed=reconstructed.split(item.from).join(item.to);
 }
 E(reconstructed,built.source,key+" complete derivation from accepted adapter");
 E(reverse(built.source,built.recipe,key),base.files["adapters/restore_nine_tail_acceptance.py.txt"],key+" complete inverse");
 A(files["prepare_packet.py"].includes(built.source),key+" exact function embedded");
}
const baseMap=JSON.parse(files["BASELINE_BYTE_MAP.json"]);
A(Object.keys(baseMap.files).length===168,"All 168 accepted baseline bodies mapped");
for(const[p,row]of Object.entries(baseMap.files)){
 E(files[row.current_path],base.files[p],"Baseline exact body "+p);
 E(textPin(files[row.current_path]),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},"Baseline exact identity "+p);
}
const delta=JSON.parse(files["controller_delta.json"]);
for(const row of delta.unchanged_functions){
 const old=functionSpans(base.files[row.baseline_file])[row.function],fresh=functionSpans(files[row.current_file])[row.function];
 E(old,fresh,"Unchanged function "+row.baseline_file+"::"+row.function);
 E(textPin(fresh),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},"Function identity "+row.function);
}
A(delta.unchanged_functions.length===20,"Twenty inherited function spans unchanged");
for(const row of delta.whole_unchanged_runtime_files)E(files[row.path],base.files[row.path],"Whole unchanged runtime/control file "+row.path);
const bdriver=base.files["q1127161716_exit_centers_gate.py"],ndriver=files[cfg.driver];
function nativeBlock(s){const start=s.indexOf("            before = h.NATIVE_PROCESSES"),end=s.indexOf("            result = ",start);return s.slice(start,end);}
E(nativeBlock(bdriver),nativeBlock(ndriver),"Strict compile replay audit native call block byte exact");
E(textPin(nativeBlock(ndriver)).sha256,"8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224","Native1015 hash");
A(textPin(nativeBlock(ndriver)).bytes===1015,"Native call block 1015 bytes");
E(textPin(functionSpans(files["successor_gate.py"]).run_stage).sha256,"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2","Actual run_stage2118 hash");
A(textPin(functionSpans(files["successor_gate.py"]).run_stage).bytes===2118,"Actual run_stage 2118 bytes");
E(textPin(files["successor_gate.py"]).sha256,"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6","Whole helper29007 hash");
E(textPin(files["lean_source.py"]).sha256,"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","Protected source guard2359 hash");
A(files["workflow.template.yml"].includes("timeout-minutes: 210"),"Existing workflow time budget");
for(const action of ["actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])A(files["workflow.template.yml"].includes(action),"Unchanged pinned action "+action);
A(files["workflow.template.yml"].includes("cancel-in-progress: false"),"No cancellation change");
A(files["workflow.template.yml"].includes("contents: write\n  actions: read"),"Existing workflow permissions");
for(const k of delta.unchanged_input_sections)E(spec[k],JSON.parse(base.files["input.json"])[k],"Original input section "+k);
A(delta.unchanged_input_sections.length===15,"Fifteen inherited input sections unchanged");
A(!files["input.json"].includes("PENDING"),"Ready input contains no pending value");
E(spec.state,"READY_FOR_ISOLATED_GATE","Ready state");
E(spec.branch,cfg.branch,"Exact isolated branch");
E(spec.modules.map(x=>x.module),[cfg.module],"One new target only");
A(spec.modules[0].type_examples.length===1&&spec.modules[0].endpoints.length===1,"One complete intended type");
store("UniversalAuthorStaticReportPartial",report);
return {checks:report.checks.length};
