async function buildW12BoundMetadata(){
const rawPut=eval("("+load("p196_put_raw_helper")+")"),P=async(key,raw)=>load(key+"_text")===raw&&load(key+"_identity")?load(key+"_identity"):await rawPut(key,raw),H=eval("("+load("p196_hash_utf8_function")+")");
const cp=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pkg="research/ci/d13_seventeen_eight_twelve_monitors",coreName="P196.UniformSixRelaxationProbe.Query20W12ObservedInlets";
const checks=[],ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
const old=load("w12_context549"),sourceCtx=load("w12_core_actual_context327"),entry=load("w12_core_actual_entries")[coreName],handoff=load("w12_core_actual_handoff"),group=load("w12_core_actual_group"),full=load("w12_core_actual_full"),byte=load("w12_core_actual_byte"),master=load("w12_core_original_master"),original=load("w12_core_original_caller"),target=load("w12_core_original_target"),original326=load("w12_original_context326"),oldPlan=load("w12_unbound_copy_plan"),oldCaller=load("w12_unbound_caller");
ok("known549 counts",Object.keys(old.modules).length===549&&Object.keys(old.files).length===1278);
ok("exact original accepted entry",eq(sourceCtx.modules[coreName],entry));
ok("exact SOURCE02",entry.source_sha256==="57b794e50051a36c24aabe0a07f1cb698d5975d676a2a53a090bbd85b4838331"&&entry.source_bytes===433628&&entry.provenance.source_blob==="408e534f47371ebcb329a5095852212054a23ef5");
ok("new pair absent from549",!old.modules[coreName]&&!old.files[entry.source]&&!old.files[entry.object]);
ok("copy-only actual status",entry.new_compilation===false&&entry.provenance.build_exit_code===0&&entry.provenance.replay_exit_code===0&&entry.provenance.endpoint_audit_exit_code===0&&entry.provenance.strict_object_and_replayed_object_identical===true);
ok("five audited endpoints",Object.keys(entry.provenance.axioms).length===5&&Object.values(entry.provenance.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
ok("original master accepted exact singleton",master.status==="passed"&&eq(master.completed_targets,[coreName])&&eq(original.target_order,[coreName])&&eq(master.modules,original.modules));
ok("original target exact",eq(master.targets[coreName],target)&&target.status==="passed"&&target.stage==="complete");
ok("original source and receipt",handoff.run_id===51890857595&&handoff.receipt_commit==="a493d007b7c6e714db8bb211525550a8c61758df"&&master.source_commit===handoff.source_commit&&entry.provenance.receipt_commit===handoff.receipt_commit);
ok("full custody one accepted",eq(full.accepted_targets,[coreName])&&full.unaccepted_targets.length===0&&full.audit_count===5);
ok("sole existing byte custody",byte.original_decodes===1&&byte.original_acquisitions===1&&byte.old_object_decodes===0&&eq(byte.object,handoff.object)&&byte.object.sha256===entry.object_sha256&&byte.object.bytes===entry.object_bytes);
ok("all current runtime pins identical",["compiler_sha256","checker_sha256","checker_commit"].every(k=>old.runtime[k]===original326.runtime[k]&&old.runtime[k]===master[k]&&old.runtime[k]===entry.provenance[k]));
const triple=r=>[r.source_sha256,r.source_bytes,r.object_sha256,r.object_bytes,r.imports];
let originalMatches=0,overlap=0;
for(const [n,r] of Object.entries(master.modules)){ok("original326 dependency "+n,!!original326.modules[n]&&eq(triple(r),triple(original326.modules[n])));originalMatches++;if(old.modules[n]){ok("known549 dependency "+n,eq(triple(r),triple(old.modules[n])));overlap++;}}
ok("original326 exact module count",originalMatches===326);
ok("core group status/order",group.original_master_status==="passed"&&eq(group.modules,[coreName])&&group.original_dependency_count===326&&group.original_receipt_commit===handoff.receipt_commit);
ok("core group master binding",group.master_sha256===load("w12_core_original_master_identity").sha256&&entry.provenance.master_sha256===group.master_sha256);
ok("core source and object binding",group.pairs[coreName].source.blob===handoff.source.blob&&group.pairs[coreName].object_sha256===entry.object_sha256&&group.pairs[coreName].object_bytes===entry.object_bytes);
ok("original output distinct",group.original_output!=="/home/runner/work/_temp/d13-seventeen-eight-twelve-monitors-monitors"&&!oldPlan.groups.filter(Boolean).some(x=>x.group.original_output===group.original_output));
const ctx=cp(old);
ctx.schema="p196-actual550-w12-support-context.v1";ctx.status="ACTUAL_ACCEPTED_COPY_ONLY_UNION";
ctx.module_count=550;ctx.file_count=1280;ctx.modules[coreName]=cp(entry);
ctx.files[entry.source]=cp(sourceCtx.files[entry.source]);ctx.files[entry.object]=cp(sourceCtx.files[entry.object]);
ctx.basis_context549=load("w12_context549_identity");ctx.core_acceptance_handoff=load("w12_core_actual_handoff_identity");
ctx.core_original_context327=load("w12_core_actual_context327_identity");
ctx.core_source02_failure_preserved=handoff.source01_failure_preserved;
ctx.additional_modules=[...old.additional_modules,coreName];
delete ctx.core_module_not_accepted;
ctx.qualification="All549 prior accepted module records and1278 file pins are preserved exactly. Only the original accepted W12 SOURCE02 pair is appended; its one original byte intake is reused. No old proof or object is executed for this metadata union.";
ctx.operations={old_object_fetches:0,old_object_decodes:0,new_object_fetches:0,new_object_decodes:0,compiler_calls:0,checker_calls:0,helper_calls:0,query_calls:0,mathematical_formatter_calls:0,activation_calls:0};
for(const[n,r]of Object.entries(old.modules))ok("preserved module "+n,eq(r,ctx.modules[n]));
for(const[n,r]of Object.entries(old.files))ok("preserved file "+n,eq(r,ctx.files[n]));
for(const[n,r]of Object.entries(ctx.modules))for(const dep of r.imports||[])if(dep.startsWith("P196."))ok("resolved accepted import "+n+" "+dep,!!ctx.modules[dep]);
const reached=new Set(),targets=oldCaller.targets;
function visit(n){if(targets[n]){for(const d of targets[n].imports)if(d.startsWith("P196."))visit(d);}else{ok("closure module "+n,!!ctx.modules[n]);if(reached.has(n))return;reached.add(n);for(const d of ctx.modules[n].imports)if(d.startsWith("P196."))visit(d);}}
oldCaller.target_order.forEach(visit);
const reachable=[...reached].sort();
ok("149 exact accepted imports",reachable.length===149&&eq(reachable,load("w12_unbound_closure").prospective_reachable_modules));
ok("only core added to prior closure",eq(reachable.filter(n=>n!==coreName),oldCaller.target_reachable_project_dependencies));
const rows={},artifacts={};
async function put(file,value,key){const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n",id=await P(key||"w12_bound_"+file.replace(/[^A-Za-z0-9]+/g,"_"),raw),pin={path:pkg+"/"+file,...id};artifacts[file]=pin;rows[pin.path]={...pin,mode:"100644"};return pin;}
const contextPin=await put("CONTEXT550.json",ctx,"w12_context550");
const groupPin={path:pkg+"/accepted/CORE_GROUP.json",...load("w12_core_actual_group_identity")};artifacts["accepted/CORE_GROUP.json"]=groupPin;rows[groupPin.path]={...groupPin,mode:"100644"};
for(const[key,file]of [["w12_core_actual_handoff","CORE_HANDOFF.json"],["w12_core_actual_context327","CORE_CONTEXT327.json"],["w12_core_actual_entries","CORE_ACCEPTED_ENTRIES.json"],["w12_core_actual_full","CORE_FULL_INTAKE.json"],["w12_core_actual_byte","CORE_BYTE_INTAKE.json"]]){
const pin={path:pkg+"/accepted/"+file,...load(key+"_identity")};artifacts["accepted/"+file]=pin;rows[pin.path]={...pin,mode:"100644"};
}
function addMaterial(pin){const row={path:pin.path,blob:pin.blob,sha256:pin.sha256,bytes:pin.bytes,mode:"100644"};if(rows[row.path])ok("consistent material "+row.path,eq([rows[row.path].blob,rows[row.path].sha256,rows[row.path].bytes],[row.blob,row.sha256,row.bytes]));rows[row.path]=row;return row;}
for(const pin of Object.values(group.records))addMaterial(pin);
for(const pin of group.evidence)addMaterial(pin);
for(const pair of Object.values(group.pairs)){addMaterial(pair.source);addMaterial(pair.encoded_object);}
const acceptance={module:coreName,entry:cp(entry),group_pin:groupPin,original_handoff:artifacts["accepted/CORE_HANDOFF.json"],original_context327:artifacts["accepted/CORE_CONTEXT327.json"],accepted_entry_map:artifacts["accepted/CORE_ACCEPTED_ENTRIES.json"],full_intake:artifacts["accepted/CORE_FULL_INTAKE.json"],byte_intake:artifacts["accepted/CORE_BYTE_INTAKE.json"],original_source_commit:handoff.source_commit,original_receipt_commit:handoff.receipt_commit,run_id:handoff.run_id,job_id:handoff.job_id,source:handoff.source,object:handoff.object,source01_failure_preserved:handoff.source01_failure_preserved,custody_repeated:false};
const acceptancePin=await put("CORE_ACCEPTANCE.json",acceptance,"w12_core_acceptance");
const plan=cp(oldPlan);plan.schema="p196-w12-copy-plan-actual550.v1";plan.status="ACTUAL_W12_CORE_BOUND_PREPARED";plan.accepted_context=contextPin;plan.core_acceptance=acceptance;plan.groups[2]={group_pin:groupPin,group:cp(group)};plan.original_unbound_plan=load("w12_unbound_copy_plan_identity");
const planPin=await put("COPY_PLAN_BOUND.json",plan,"w12_bound_copy_plan");
const closure={status:"ACTUAL_ACCEPTED_IMPORT_CLOSURE",accepted_context:contextPin,accepted_count:149,accepted_modules:Object.fromEntries(reachable.map(n=>[n,cp(ctx.modules[n])])),pending_modules:[],reachable_modules:reachable,original_unbound_closure:load("w12_unbound_closure_identity"),object_reads:0,compiler_calls:0};
const closurePin=await put("IMPORT_CLOSURE.json",closure,"w12_bound_closure");
const counts={actual_accepted_modules:550,actual_accepted_files:1280,new_targets:3,new_audits:27,input_files:1283,reachable_accepted:149,original_groups:3};
const spec=cp(load("w12_unbound_spec"));spec.status="PREPARED_NEW_TARGETS_ONLY_PENDING_ROOT_ACTIVATION";spec.accepted_context=contextPin;spec.core_acceptance=acceptancePin;spec.counts=counts;spec.original_unbound_spec=load("w12_unbound_spec_identity");
const specPin=await put("TARGET_SPEC.json",spec,"w12_bound_spec");
const materials=cp(load("w12_unbound_materials"));materials.status="ALL_ORIGINAL_MATERIAL_BINDINGS_PRESENT";const materialMap=new Map(materials.files.map(x=>[x.path,x]));for(const pin of [...Object.values(group.records),...group.evidence,...Object.values(group.pairs).flatMap(x=>[x.source,x.encoded_object])]){const before=materialMap.get(pin.path);if(before)ok("old/new material equality "+pin.path,before.blob===pin.blob&&before.sha256===pin.sha256&&before.bytes===pin.bytes);else materialMap.set(pin.path,{path:pin.path,blob:pin.blob,sha256:pin.sha256,bytes:pin.bytes});}
materials.files=[...materialMap.values()].sort((a,b)=>a.path.localeCompare(b.path));materials.original_groups=3;materials.core_group=load("w12_core_actual_group_identity");materials.original_unbound_materials=load("w12_unbound_materials_identity");const materialsPin=await put("MATERIAL_TABLE_BOUND.json",materials,"w12_bound_materials");
const review={schema:"p196-w12-actual550-binding-review.v1",status:"PASS_METADATA_ONLY",core_handoff:load("w12_core_actual_handoff_identity"),source:handoff.source,old_context549:load("w12_context549_identity"),actual_context550:contextPin,original_dependency_triples:originalMatches,shared_dependency_triples:overlap,counts,checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),operations:ctx.operations};
const reviewPin=await put("CORE_BINDING_REVIEW.json",review,"w12_core_binding_review");
const result={package:pkg,context:ctx,contextPin,acceptance,acceptancePin,plan,planPin,closure,closurePin,spec,specPin,materials,materialsPin,reviewPin,counts,rows:Object.values(rows),artifacts,reachable,check_count:checks.length,original_dependency_triples:originalMatches,shared_dependency_triples:overlap};
store("w12_bound_metadata",result);return {context:contextPin,plan:planPin,review:reviewPin,counts,checks:checks.length,materials:materials.files.length,staged_rows:Object.keys(rows).length};
}
