
function validateSeventeenRepairedTarget(files,row,index) {
 const B=x=>typeof x==="string"?x:x.content,P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(x,m)=>{if(!x)throw Error(m);},pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const name=row.module,short=name.split(".").pop(),prefix="targets/"+short+"/",source=files["sources/"+short+".lean.txt"],audit=files[row.audit_path];
 const raw=[files[prefix+"SOURCE_PACKET.json"],files[prefix+"independent_source_delta_review.json"],files[prefix+"original_full_source_packet.json"],files[prefix+"original_full_source_review.json"]];
 const authorities=[
 ["c8973717f350d03e2832c142c6cfd3ee42ddfa49","45a2ffca8f182e489c5de5362622f3fe01a55ede","f41b957a980bb73f0c5fe7d83cc6920f712d55f0","c89c299b5b541b95da99ea2835ac91344eb7d7df"],
 ["f6d315763d3733661602f1663a1805250c1cd525","953c9c005ce9b0b9214b660941b39c3ca5621bd7","8af7a2ca7060b690d8b38b329189d95c7b0526eb","4c37a21113ef04dd5eb74117ed143561df9da024"]
 ][index];
 ok(eq(raw.map(s=>P(s).git_blob),authorities),"four immutable authorities");
 const [packet,review,original,full]=raw.map(JSON.parse),meta=JSON.parse(files[prefix+"ENDPOINTS.json"]),oldMeta=JSON.parse(B(original.files["ENDPOINTS.json"])),oldSource=B(original.files[short+".lean.txt"]);
 ok(B(packet.files[short+".lean.txt"])===source&&B(packet.files["ImportedAudit.lean.txt"])===audit,"current source and audit bodies");
 ok(B(packet.files["ENDPOINTS.json"])===files[prefix+"ENDPOINTS.json"],"current metadata bytes");
 ok(B(original.files["ImportedAudit.lean.txt"])===audit,"unchanged original audit bytes");
 for(const [kind,body]of [["source",source],["audit",audit]]){ok(pin(review[kind],P(body)),"current reviewed "+kind);ok(row[kind+"_bytes"]===P(body).bytes&&row[kind+"_sha256"]===P(body).sha256,"current row "+kind);}
 ok(review.module===name&&review.reviewer==="/root/direct196_frontier"&&review.source_author==="/root","independent delta ownership");
 ok(review.status==="PASS_NARROW_INDEPENDENT_TYPED_ALIAS_REPAIR"&&review.static_check_count===[108,130][index],"delta verdict");
 ok(review.static_checks.length===review.static_check_count&&review.static_checks.every(c=>c.pass===true),"all delta checks");
 ok(review.source_correction_requested===false&&review.native_execution===false&&review.original_run_reacquisition===false,"delta execution scope");
 ok(pin(review.packet,P(raw[0]))&&pin(review.original_source,P(oldSource)),"delta packet and old source");
 ok(eq(review.full_type_examples,row.type_examples)&&review.full_audit===audit,"current full types");
 ok(full.module===name&&full.status===[ "PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING","PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING"][index],"original full verdict");
 ok(pin(full.packet,P(raw[2]))&&pin(full.source,P(oldSource))&&pin(full.audit,P(audit)),"original full reviewed pins");
 let headers;
 if(index===0){ok(full.check_count===215&&full.checks.length===215&&full.checks.every(c=>typeof c==="string"&&c.length>0),"original full1 check schema");ok(full.correction_requested===false&&full.full_imported_audit===audit,"original full1 audit");headers=[full.reviewed_public_type];}
 else{ok(full.static_check_count===272&&full.static_checks.length===272&&full.static_checks.every(c=>c.passed===true),"original full3 checks");ok(eq(full.source_corrections_requested,[])&&full.full_audit===audit,"original full3 audit");headers=full.full_public_declarations;}
 ok(eq(headers.map(s=>s.trim()),review.public_headers.map(s=>s.trim())),"unchanged public declarations");
 for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"]){ok(eq(oldMeta[k],meta[k]),"unchanged old metadata "+k);ok(eq(row[k],meta[k]),"current row metadata "+k);}
 ok(eq(packet.repair.replacements,review.replacements)&&review.replacements.length===2,"exact two reviewed edits");
 let rebuilt=oldSource;
 for(const {before,after}of review.replacements){ok(rebuilt.split(before).length===2&&source.split(after).length===2,"unique proof replacement");rebuilt=rebuilt.replace(before,after);}
 ok(rebuilt===source,"entire source inverse");
 const count=[1,3][index],order=["examples_then_queries","queries_then_examples"][index];
 ok(row.endpoints.length===count&&row.type_examples.length===count&&row.audit_layout==="batched"&&row.audit_query_order===order,"literal full scope");
 const queries=row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 const rendered=row.audit_header+(order==="queries_then_examples"?queries+"\n"+row.type_examples.join("\n"):row.type_examples.join("\n")+"\n"+queries);
 ok(audit===rendered,"exact original audit order");
 ok(eq(["packet_blob","review_blob","original_packet_blob","original_full_review_blob"].map(k=>row.source_origin[k]),authorities),"row source authorities");
 return {module:name,full_type_count:count,delta_checks:review.static_check_count,old_full_checks:index?272:215,source:P(source),audit:P(audit),public_headers:headers.map(s=>s.trim()),audit_query_order:order};
}

function checkSeventeenPairAuthor(ctx) {
 const checks=[],C=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const f=ctx.files,spec=ctx.spec,facts=ctx.facts,base=ctx.baseline,ret=ctx.retention;
 const control=buildSeventeenPairControls(base,facts,ctx.authorities,ctx.reviewBlock),support=buildSeventeenPairSupport(base,facts);
 const rawNames={[facts.preparer]:"prepare_offset_pair.py",[facts.driver]:"offset_seven_wrap_two_gate.py"};
 const computed={[facts.preparer]:control.prepare,[facts.driver]:control.driver,"workflow.template.yml":support.workflow_template,"export_console_evidence.py":support.exporter,"save_job_outcomes.py":support.outcome};
 for(const [path,raw]of Object.entries(computed))C("Exact reproducible control "+path,f[path]===raw);
 for(const path of Object.keys(computed)){
  const recipe=[...control.changes,...support.changes].filter(r=>r.path===path),history=[];let raw=base[rawNames[path]||path];
  for(const [n,r]of recipe.entries()){
   const positions=[];for(let at=0;;){const i=raw.indexOf(r.from,at);if(i<0)break;positions.push(i);at=i+r.from.length;}
   C("Forward exact replacement count "+path+"/"+n,positions.length===r.count&&eq(positions,r.positions));
   const before=raw;raw=raw.split(r.from).join(r.to);history.push({before,after:raw,from:r.from,to:r.to,positions:positions.map((x,i)=>x+i*(r.to.length-r.from.length))});
  }
  C("Forward complete reconstruction "+path,raw===f[path]);
  for(const [n,r]of history.reverse().entries()){
   C("Inverse exact stage "+path+"/"+n,raw===r.after);
   for(const pos of [...r.positions].reverse()){C("Inverse exact position "+path+"/"+n+"/"+pos,raw.slice(pos,pos+r.to.length)===r.to);raw=raw.slice(0,pos)+r.from+raw.slice(pos+r.to.length);}
   C("Inverse complete prior body "+path+"/"+n,raw===r.before);
  }
  C("Exact whole original control recovered "+path,raw===base[rawNames[path]||path]);
 }
 for(const [name,r]of Object.entries(ret)){C("Preserved baseline body "+name,f[r.retained_path]===base[name]);C("Preserved baseline pin "+name,eq(P(f[r.retained_path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 C("Complete exact baseline inventory",Object.keys(ret).length===95&&eq(Object.keys(ret).sort(),Object.keys(base).sort()));
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json","validate_original_texts.js","validate_original_incoming_texts.js","ORIGINAL_INCOMING_BINDING_CHECKS.json"])
  C("Byte-exact accepted helper or binding "+name,f[name]===base[name]);
 const spans=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,a[i+1]?.index??s.length).trimEnd();return out;};
 const preserved=[];
 for(const [newPath,oldPath]of Object.entries(rawNames)){
  const old=spans(base[oldPath]),now=spans(f[newPath]);
  for(const [name,raw]of Object.entries(old))if(name!=="main"&&!(newPath===facts.driver&&name==="expected_audit")){C("Unchanged inherited function "+newPath+"/"+name,raw===now[name]);preserved.push({file:newPath,name,...P(raw)});}
 }
 const native=s=>{const a=s.indexOf('            records.append(h.run_stage("compile",'),z=s.indexOf("            axioms = h.parse_axioms(",a);if(a<0||z<0)throw Error("native span");return s.slice(a,z);};
 C("Exact accepted native call block",native(control.driver)===native(base["offset_seven_wrap_two_gate.py"]));
 C("Exact current compile/replay/audit span 686 bytes",P(native(control.driver)).bytes===686&&P(native(control.driver)).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5");
 C("Whole accepted successor helper 29007",P(f["successor_gate.py"]).bytes===29007&&P(f["successor_gate.py"]).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 C("Exact runtime hydrator",P(f["consumer_runtime_hydrate.py"]).sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867");
 C("Exact full-source policy",P(f["lean_source.py"]).bytes===2359&&P(f["lean_source.py"]).sha256==="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764");
 C("Exactly two new and four endpoints",eq(spec.scope,{new_module_count:2,new_endpoint_count:4,new_native_processes:6,old_module_count:3,old_native_processes:0,project_import_closure_count:5}));
 C("Fixed new module order",eq(spec.modules.map(r=>r.module),control.modules));
 C("Genuine accepted import readiness",spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2"&&!JSON.stringify(spec).includes("PENDING"));
 for(const key of ["dependencies","accepted_repeat_zero","accepted_incoming","toolchain","checker_commit","runtime"])C("Exact unchanged accepted input "+key,eq(spec[key],ctx.baseSpec[key]));
 C("Successful offset-seven excluded",!spec.modules.some(r=>r.module.endsWith(".ElevenFiveFourTenSevenIncoming"))&&!Object.keys(spec.source_origins).some(n=>n.endsWith(".ElevenFiveFourTenSevenIncoming")));
 const targetResults=[];
 for(let i=0;i<2;i++){
  const row=spec.modules[i],short=row.module.split(".").pop(),prefix="targets/"+short+"/";
  const v=validateSeventeenRepairedTarget(f,row,i);C("Complete current full and delta source review "+short,true);targetResults.push(v);
  C("Exact source origin mapping "+short,eq(row.source_origin,spec.source_origins[row.module])&&row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
  for(const [file,key]of [["SOURCE_PACKET.json","packet"],["independent_source_delta_review.json","review"],["original_full_source_packet.json","original_packet"],["original_full_source_review.json","original_full_review"]]){
   const p=P(f[prefix+file]);C("Source authority descriptor "+short+"/"+file,row.source_origin[key+"_blob"]===p.git_blob&&row.source_origin[key+"_bytes"]===p.bytes&&row.source_origin[key+"_sha256"]===p.sha256);
  }
  C("Literal imports exactly bound "+short,eq([...f["sources/"+short+".lean.txt"].matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),row.imports));
  C("No new original object supplied "+short,!Object.keys(f).some(p=>p.endsWith(short+".olean")));
  C("Every literal full type is example "+short,row.type_examples.every(s=>/^example(?:\s|:|$)/.test(s)));
  C("Exact axiom endpoint names "+short,eq([...f[row.audit_path].matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),row.endpoints));
 }
 C("All four endpoint names distinct",new Set(spec.modules.flatMap(r=>r.endpoints)).size===4);
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 const sources={[R]:f["original-repeat-zero/source.lean.txt"],[I]:f["original-incoming/source.lean.txt"]};
 for(const row of spec.modules)sources[row.module]=f["sources/"+row.module.split(".").pop()+".lean.txt"];
 for(const n of [R,I])C("Exact accepted source "+n,P(sources[n]).sha256===spec.dependencies[n].source_sha256);
 const todo=spec.modules.map(r=>r.module),closure=new Set();
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;closure.add(n);if(n===F)continue;C("Literal closure source "+n,typeof sources[n]==="string");todo.push(...[...sources[n].matchAll(/^import\s+(P196\.[A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]));}
 C("Exact five-module closure ending at accepted Foundation",eq([...closure].sort(),[F,R,I,...control.modules].sort()));
 C("Validation-only original CenterGap prefix not imported",!closure.has("P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap")&&spec.accepted_incoming.restoration_scope.original_prefix_objects_restored===false);
 const prepared=reproduceSeventeenPairPreparation(f,spec);
 C("Deterministic exact prepared control",prepared.raw===ctx.prepared.raw);
 C("Exactly77 prepared files",Object.keys(prepared.files).length===77);
 C("Same actual accepted Foundation copy receipt",prepared.receipts["FOUNDATION_COPY_RECEIPT.json"].raw===f["original-incoming/foundation_copy.json"]);
 C("Same actual accepted RepeatZero copy receipt",prepared.receipts["REPEAT_ZERO_COPY_RECEIPT.json"].raw===f["original-incoming/repeat_zero_copy.json"]);
 C("Same Incoming copy receipt as reviewed baseline",prepared.receipts["INCOMING_COPY_RECEIPT.json"].raw===ctx.basePrepared.receipts["INCOMING_COPY_RECEIPT.json"].raw);
 C("Copy-only all receipt counters",Object.values(prepared.receipts).every(r=>r.value.native_processes===0&&r.value.dependency_compilations===0&&r.value.dependency_replays===0));
 const work=Object.keys(prepared.files).filter(p=>p.startsWith("work/"));
 C("Five source and three copied old object files",work.filter(p=>p.endsWith(".lean")).length===5&&work.filter(p=>p.endsWith(".olean")).length===3);
 C("Only original Foundation trace",eq(work.filter(p=>p.endsWith(".trace")),["work/P196/Foundations/LychrelDigitSums.trace"]));
 C("No accepted prefix object restored",!work.some(p=>p.includes("RepeatZeroCenterGap")));

 C("Current control contains only fixed source authorities",eq(Object.keys(prepared.control.source_origins),control.modules)&&!prepared.raw.includes("PENDING"));
 for(const row of spec.modules){const short=row.module.split(".").pop();for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","independent_source_delta_review.json","original_full_source_packet.json","original_full_source_review.json"])C("All exact provenance staged "+short+"/"+name,Object.hasOwn(prepared.files,"provenance/targets/"+short+"/"+name));}
 C("All original Incoming receipt bodies retained",Object.entries(base).filter(([p])=>p.startsWith("original-incoming/")).every(([p,s])=>f[p]===s));
 C("All original RepeatZero receipt bodies retained",Object.entries(base).filter(([p])=>p.startsWith("original-repeat-zero/")).every(([p,s])=>f[p]===s));
 const priorValidation=JSON.parse(f["ORIGINAL_INCOMING_BINDING_CHECKS.json"]);
 C("Preserved prior complete308 text validation",priorValidation.check_count===308&&priorValidation.checks.every(c=>c.passed));
 const failed=JSON.parse(f["history/failed-f41b/ORIGINAL_COMPILE.json"]),failedSource=f["history/failed-f41b/ORIGINAL_FAILED_SOURCE.lean.txt"],failedLog=f["history/failed-f41b/ORIGINAL_COMPILE.log"];
 C("Actual failed compile retained",failed.stage==="compile"&&failed.exit_code===1&&failed.status==="FAIL");
 C("Actual failed source and log bound",failed.source_sha256===P(failedSource).sha256&&failed.log_sha256===P(failedLog).sha256);
 C("Old failed source equals complete full review original",failedSource===JSON.parse(f["targets/ElevenFiveFourSeventeenNineIncoming/original_full_source_packet.json"]).files["ElevenFiveFourSeventeenNineIncoming.lean.txt"].content);
 const outcome=JSON.parse(f["history/OFFSET_SEVEN_ROOT_ACCEPTANCE.json"]),custody=JSON.parse(f["history/ORIGINAL_PAIR_CUSTODY_LOCATOR.json"]);
 C("Actual Root accepted71a raw approval retained",P(f["history/OFFSET_SEVEN_ROOT_ACCEPTANCE.json"]).git_blob==="07156ac8878d2370cc1eec8c1e7d61100b628501"&&outcome.status==="ACCEPTED_ORIGINAL_FIRST_FULL1_AGGREGATE_FAILED");
 C("Mixed actual outcome not relabeled as full success",outcome.module==="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"&&String(outcome.run)==="51920695909");
 C("Exact failed-pair custody remains immutable",custody.carrier==="f7a5f5a813aef0ec967715ca2c294bfd8c6af247"&&custody.whole_log.git_blob==="4fa6a683948e7be6e91f753a1a775e7092b5105f");
 C("No old provider acquisition repeated",custody.original_log_acquisitions===1&&custody.original_archive_acquisitions===0&&custody.full_custody_files_reacquired_by_controller_author===0);
 const workflow=f["workflow.template.yml"],exporter=f["export_console_evidence.py"];
 C("Explicit bash pipeline handling",workflow.includes("defaults:\n  run:\n    shell: bash"));
 C("Only contents-read/actions-read permissions",workflow.includes("permissions:\n  contents: read\n  actions: read")&&!workflow.includes("contents: write"));
 C("Dedicated exact branch and payload paths",workflow.includes(facts.branch)&&workflow.includes(facts.directory)&&workflow.includes(facts.workflow_path));
 C("No manually repeatable dispatch or schedule added",!workflow.includes("workflow_dispatch")&&!workflow.includes("schedule:"));
 C("Exact old runtime artifact",workflow.includes("actions/artifacts/17786433755/zip"));
 C("Exact narrow unchanged runner setup",workflow.includes('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883')&&!workflow.includes("chown -R"));
 C("Preserve partial original outcomes and archive",workflow.includes("save_job_outcomes.py")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&(workflow.match(/if: always\(\)/g)||[]).length===3);
 C("Six-stage scope with four full endpoint audits",control.driver.includes('h.NATIVE_PROCESSES == 6')&&control.driver.includes('"native_processes": 6')&&control.driver.includes("TWO_MODULES_FOUR_ENDPOINTS_PASS"));
 C("Exact original runtime and object snapshot guards",control.driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")')&&control.driver.includes("h.check_snapshots(snapshots)")&&control.driver.includes("h.validate_runtime(args, control)"));
 C("Strict payload and prepared membership guards retained",control.prepare.includes("set(manifest['files'])|{'payload_manifest.json'}")&&control.driver.includes('set(control["files"]) | {"control.json"}'));
 C("Current reviews checked before original fetch",control.prepare.indexOf("PASS_NARROW_INDEPENDENT_TYPED_ALIAS_REPAIR")<control.prepare.indexOf("originals={role:fetch("));
 C("Accepted receipt validation before native work",control.driver.indexOf("incoming_adapter.validate_incoming(")<control.driver.indexOf('work = output / "work"'));
 C("All source authorities have actual created blobs",Object.values(ctx.authorities).every(a=>a.length===4&&a.every(s=>/^[0-9a-f]{40}$/.test(s))));
 const allow=[...exporter.slice(exporter.indexOf("ALLOWLIST = ("),exporter.indexOf("\ndef ")).matchAll(/\("([^"]+)",\s*(\d+)\)/g)].map(m=>[m[1],Number(m[2])]);
 C("Literal48 bounded exporter members",allow.length===48&&new Set(allow.map(r=>r[0])).size===48);
 C("Exporter excludes old proof bodies",allow.every(([p])=>!p.includes("LychrelDigitSums")&&!p.includes("ElevenFiveFourFiveRepeatZero.lean")&&!p.includes("ElevenFiveFourFiveRepeatZero.olean")&&!p.includes("ElevenFiveFourFiveRepeatZeroIncoming.lean")&&!p.includes("ElevenFiveFourFiveRepeatZeroIncoming.olean")));
 C("Only new two objects allowed",allow.filter(([p])=>p.endsWith(".olean")).length===2&&allow.filter(([p])=>p.endsWith(".olean")).every(([p])=>control.modules.some(n=>p.endsWith(n.split(".").pop()+".olean"))));
 C("Exporter exact capacity and framing",exporter.includes('PREFIX = "P196_R91_SEVENTEEN_NINE_FOLLOWING_TWO_BYTES_V1"')&&exporter.includes("CHUNK_BYTES = 32768")&&exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024"));
 C("Exporter no process/network/acceptance/ref writes",!/\b(?:subprocess|urllib|requests|Popen|run_stage|exec_command)\b/.test(exporter));
 C("Preparation fixed audit orders",control.prepare.includes('AUDIT_QUERY_ORDERS=["examples_then_queries","queries_then_examples"]')&&control.prepare.includes("row['audit_query_order']==AUDIT_QUERY_ORDERS[index]"));
 C("Driver fixed audit orders",control.driver.includes('[row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS'));
 const negative=[];
 for(const [name,mutate]of [
  ["wrong current source body",x=>{x.files["sources/ElevenFiveFourSeventeenNineIncoming.lean.txt"]+="\n";}],
  ["wrong original full audit",x=>{x.files[x.row.audit_path]+="\n";}],
  ["wrong current endpoint type",x=>{x.row.type_examples[0]+=" ";}],
  ["wrong fixed query order",x=>{x.row.audit_query_order="queries_then_examples";}],
  ["wrong current review authority",x=>{x.row.source_origin.review_blob="0".repeat(40);}],
  ["tampered actual delta verdict",x=>{const p="targets/ElevenFiveFourSeventeenNineIncoming/independent_source_delta_review.json",r=JSON.parse(x.files[p]);r.status="PASS";x.files[p]=JSON.stringify(r);}],
  ["tampered original source review",x=>{x.files["targets/ElevenFiveFourSeventeenNineIncoming/original_full_source_review.json"]+=" ";}]
 ]){
  const x={files:{...f},row:clone(spec.modules[0])};mutate(x);let rejected=false;try{validateSeventeenRepairedTarget(x.files,x.row,0);}catch(_){rejected=true;}
  C("Negative source guard rejects "+name,rejected);negative.push(name);
 }
 const baseModel=reproduceOffsetPairPreparation(base,ctx.baseSpec);
 C("Actual old prepared-control reproduction retained",baseModel.raw===ctx.basePrepared.raw&&P(baseModel.raw).git_blob==="d6022a47652afeacd924a0ca4d8e6b691ffc7ea8");
 return {schema:"p196-seventeen-nine-following-two-author-checks-v1",status:"PASS_COMPLETE_INACTIVE_DATA_AND_TEXT_CONTROLLER",
  check_count:checks.length,checks,targets:targetResults,preserved_functions:preserved,
  recipes:{preparer:control.changes.filter(r=>r.path===facts.preparer).length,driver:control.changes.filter(r=>r.path===facts.driver).length,support:support.changes.length},
  baseline_retained_files:Object.keys(ret).length,prepared_control:prepared.pin,prepared_file_count:Object.keys(prepared.files).length,
  actual_original_prepared_control:ctx.basePrepared.pin,reused_original_text_validation_count:308,semantic_closure:[...closure].sort(),
  negative_checks:negative,current_native_stages:6,old_native_stages:0,full_endpoint_count:4,
  execution:{engine:"V8 pure JavaScript",python_executed:false,ast_executed:false,generated_controller_executed:false,native_executed:false,provider_acquisitions:0,ref_mutations:0},
  limitations:["Controller Python and Lean were not executed by this author.","Actual original binary bodies remain copied and hashed by the hosted preparer; the author validates the genuine original approved pins and unchanged copy-only adapters.","Root owns activation and original custody after an independent controller review."]};
}
