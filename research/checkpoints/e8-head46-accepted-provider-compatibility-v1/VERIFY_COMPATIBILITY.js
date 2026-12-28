function verifyCompatibility(inputs, integrity) {
"use strict";
const checks=[], parsed={};
const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
const eq=(id,a,b)=>{const ok=stable(a)===stable(b);checks.push({id,status:ok?"PASS":"FAIL",...(ok?{}:{actual:a,expected:b})});return ok;};
const ok=(id,test)=>eq(id,!!test,true), keys=o=>Object.keys(o).sort();
const J=n=>parsed[n]||(parsed[n]=JSON.parse(inputs[n].text));
const pin=n=>inputs[n].pin, core=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
for(const n of keys(inputs))eq("input."+n,integrity.textPin(inputs[n].text),core(pin(n)));
const P="P196.NeutralNineCap.";
const specs=[
["EightBulkLeftBoundaryCropClock","Crop","CropTarget",5,101],
["EightBulkOddEighteenPredecessor","Native9","Target_EightBulkOddEighteenPredecessor",4,101],
["EightBulkEvenNineBalance","Native9","Target_EightBulkEvenNineBalance",2,102],
["EightBulkEighteenIntervalPullback","Native9","Target_EightBulkEighteenIntervalPullback",3,103],
["EightBulkNineIntervalExactProfile","Profile","ProfileReceipt",4,104],
["EightBulkPhaseEightSuffixRestriction","Phase8","Phase8Target",4,103]];
const modules=specs.map(s=>P+s[0]), original=J("Original622Map"),dep=J("HeadDependencies");
const maps={Crop:J("CropMap"),Native9:J("Native9Map"),Phase8:J("Phase8Map")};
const extras={Crop:[modules[0]],Native9:modules.slice(1,4),Phase8:[modules[5]]};
eq("original.count",keys(original).length,622);
for(const [name,map]of Object.entries(maps)){
eq("map."+name+".count",keys(map).length,622+extras[name].length);
eq("map."+name+".extras",keys(map).filter(n=>!(n in original)),extras[name].slice().sort());
for(const n of keys(original))eq("map."+name+".full."+n,map[n],original[n]);
}
const overlaps=[];
for(const [a,b]of[["Crop","Native9"],["Crop","Phase8"],["Native9","Phase8"]]){
const both=keys(maps[a]).filter(n=>n in maps[b]);
eq("overlap."+a+"."+b+".names",both,keys(original));
for(const n of both)eq("overlap."+a+"."+b+"."+n,maps[a][n],maps[b][n]);
overlaps.push({left:a,right:b,complete_identical_records:both.length});
}
const logical=dep.logical_modules;
eq("head.original_count",keys(dep.original622_records).length,102);
for(const n of keys(dep.original622_records)){
eq("head.original."+n,dep.original622_records[n],original[n]);
eq("head.original_imports."+n,logical[n].imports,original[n].imports);
}
eq("head.accepted_six",dep.separately_accepted_modules.map(x=>x.module).sort(),modules.slice().sort());
eq("head.pending_count",dep.pending_suppliers.length,6);
eq("head.logical_count",keys(logical).length,115);
eq("head.runtime_map",dep.runtime_input_map,null);
eq("head.runtime_admission",dep.runtime_input_admission,null);
eq("head.no_created_union",dep.accepted_object_union_created,false);
const position=new Map(dep.logical_order.map((n,i)=>[n,i]));
eq("head.topology_unique",position.size,115);
eq("head.topology_names",dep.logical_order.slice().sort(),keys(logical));
for(const [n,r]of Object.entries(logical))for(const im of r.imports){
if(im.startsWith("P196.")){
ok("head.import_present."+n+"."+im,im in logical);
ok("head.import_order."+n+"."+im,position.get(im)<position.get(n));
}else ok("head.external."+n+"."+im,["Std","Lean.PrivateName"].includes(im));
}
function closure(seeds){const seen=new Set(),ext=new Set();function visit(n){if(seen.has(n))return;if(!(n in logical)){ext.add(n);return;}seen.add(n);logical[n].imports.forEach(visit);}seeds.forEach(visit);return{modules:[...seen].sort(),external:[...ext].sort()};}
const sixClosure=closure(modules),headClosure=closure([dep.target.module]),perProvider={};
eq("closure.six_count",sixClosure.modules.length,108);
eq("closure.six_originals",sixClosure.modules.filter(n=>n in original),keys(dep.original622_records));
eq("closure.six_extras",sixClosure.modules.filter(n=>!(n in original)),modules.slice().sort());
eq("closure.six_external",sixClosure.external,["Lean.PrivateName","Std"]);
eq("closure.head",headClosure.modules,keys(logical));
eq("closure.head_external",headClosure.external,["Lean.PrivateName","Std"]);
const masters=Object.fromEntries(["Crop","Native9","Phase8","Profile"].map(n=>[n,J(n+"Master")]));
const toolFields=["compiler_version","compiler_sha256","checker_sha256","checker_commit","checker_tree"];
const toolchain=Object.fromEntries(toolFields.map(k=>[k,masters.Crop[k]]));
eq("compiler.exact",toolchain,{
compiler_version:"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
compiler_sha256:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
checker_sha256:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
checker_commit:"e11f65c651edd58d68ba260015d2bfde5102cd7f",
checker_tree:"2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"});
for(const [name,m]of Object.entries(masters)){
const base=name==="Profile"?maps.Native9:original;
eq("master."+name+".input_names",keys(m.verified_import_bindings),keys(base));
for(const n of keys(base))eq("master."+name+".full_input."+n,m.verified_import_bindings[n],base[n]);
for(const f of toolFields)eq("master."+name+"."+f,m[f],toolchain[f]);
eq("master."+name+".no_accepted_compile",m.existing_pairs_compilation,false);
eq("master."+name+".no_accepted_replay",m.existing_pairs_replay,false);
eq("master."+name+".input_map",m.native_input_contract.modules_sha256,pin(name==="Profile"?"Native9Map":"Original622Map").sha256);
eq("master."+name+".input_pairs",m.native_input_contract.pairs,name==="Profile"?625:622);
eq("master."+name+".status",m.status,["Phase8","Profile"].includes(name)?"failed":"passed");
}

const acceptance=J("ProfileAcceptance"),profileRecord=acceptance.modules.find(x=>x.module===modules[4]);
eq("profile.accepted_prefix_count",acceptance.modules.length,2);
for(const [f,n]of[["map","Native9Map"],["receipt","Native9Receipt"],["plan","Native9Plan"]])eq("profile.base_"+f,core(acceptance.accepted_input[f]),core(pin(n)));
eq("profile.base_contract",acceptance.accepted_input.contract,masters.Profile.native_input_contract);
eq("profile.failed_master_retained",acceptance.producer_failed_master_retained,true);
eq("profile.master_pin",core(acceptance.master),core(pin("ProfileMaster")));
eq("profile.source_plan",core(acceptance.source_plan),core(pin("ProfilePlan")));
eq("profile.source_plan_digest",pin("ProfilePlan").sha256,masters.Profile.source_plan_sha256);
eq("profile.source_binding",J("ProfilePlan").modules[modules[4]],masters.Profile.new_source_bindings[modules[4]]);
const providers=[];
for(const [short,cohort,receiptName,count,closureCount]of specs){
const n=P+short,m=masters[cohort],receipt=J(receiptName);
const record=cohort==="Profile"?profileRecord:maps[cohort][n];
const frozen=dep.separately_accepted_modules.find(x=>x.module===n);
eq("provider."+n+".full_record",frozen.complete_record,record);
eq("provider."+n+".source_pin",core(frozen.source),core(pin("Source_"+short)));
const source=inputs["Source_"+short].text;
const imports=[...source.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
eq("provider."+n+".source_imports",imports,logical[n].imports);
eq("provider."+n+".record_imports",cohort==="Profile"?m.new_source_bindings[n].imports:record.imports,imports);
const declaredNamespace="NeutralNineCap."+short;
const ns=[...source.matchAll(/^namespace\s+(\S+)\s*$/gm)],ends=[...source.matchAll(/^end\s+(\S+)\s*$/gm)];
eq("provider."+n+".single_namespace",ns.map(x=>x[1]),[declaredNamespace]);
eq("provider."+n+".single_end",ends.map(x=>x[1]),[declaredNamespace]);
const selectors=[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)];
for(const [i,s]of selectors.entries())ok("provider."+n+".in_namespace_selector."+i,ns.length===1&&ends.length===1&&ns[0].index<s.index&&s.index<ends[0].index&&!s[1].includes("."));
eq("provider."+n+".source_endpoints",selectors.map(x=>declaredNamespace+"."+x[1]),record.endpoints);
eq("provider."+n+".endpoint_count",record.endpoints.length,count);
eq("provider."+n+".source_digest",pin("Source_"+short).sha256,cohort==="Profile"?record.source.sha256:record.source_sha256);
eq("provider."+n+".complete_target",receipt,m.targets[n]);
eq("provider."+n+".target_module",receipt.module,n);
eq("provider."+n+".target_source",receipt.source_sha256,pin("Source_"+short).sha256);
eq("provider."+n+".target_object",receipt.object_sha256,cohort==="Profile"?record.object.sha256:record.object_sha256);
eq("provider."+n+".target_endpoints",receipt.endpoints,record.endpoints);
eq("provider."+n+".target_status",receipt.status,"passed");
eq("provider."+n+".target_stage",receipt.stage,"complete");
ok("provider."+n+".completed",m.completed_targets.includes(n));
for(const stage of["build","replay","endpoint_audit"]){
eq("provider."+n+"."+stage+".status",receipt[stage].status,"passed");
eq("provider."+n+"."+stage+".exit",receipt[stage].exit_code,0);
eq("provider."+n+"."+stage+".timeout",receipt[stage].wall_timeout,false);
ok("provider."+n+"."+stage+".master_action",m.actions.some(x=>stable(x)===stable(receipt[stage])));
}
for(const flag of["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"])eq("provider."+n+"."+flag,receipt[flag],true);
eq("provider."+n+".axiom_names",keys(receipt.axioms),record.endpoints.slice().sort());
for(const ep of record.endpoints)ok("provider."+n+".allowed_axioms."+ep,receipt.axioms[ep].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
const cl=closure([n]);perProvider[n]=cl;eq("provider."+n+".closure",cl.modules.length,closureCount);
if(cohort==="Profile"){eq("provider.profile.receipt",core(record.receipt),core(pin(receiptName)));}
else{
eq("provider."+n+".master_provenance",record.provenance.master_sha256,pin(cohort+"Master").sha256);
eq("provider."+n+".receipt_provenance",record.provenance.target_receipt_sha256,pin(receiptName).sha256);
eq("provider."+n+".full_source_binding",record.provenance.original_source_binding,m.new_source_bindings[n]);
eq("provider."+n+".source_commit",record.provenance.source_commit,m.source_commit);
eq("provider."+n+".source_tree",record.provenance.source_tree,m.source_tree);
}
providers.push({module:n,source:core(pin("Source_"+short)),object_sha256:receipt.object_sha256,receipt:core(pin(receiptName)),master:core(pin(cohort+"Master")),endpoints:record.endpoints,closure_count:cl.modules.length});
}
const tuples={};
for(const name of["Crop","Native9","Phase8"]){
const receipt=J(name+"Receipt"),plan=J(name+"Plan"),map=maps[name],artifact=receipt.artifact;
const tuple={pairs:keys(map).length,modules_sha256:pin(name+"Map").sha256,intake_receipt_sha256:pin(name+"Receipt").sha256,source_plan_sha256:pin(name+"Plan").sha256};
tuples[name]=tuple;
eq("intake."+name+".map",receipt.modules_sha256,tuple.modules_sha256);
eq("intake."+name+".plan",receipt.source_plan_sha256,tuple.source_plan_sha256);
eq("intake."+name+".pairs",receipt.pairs,tuple.pairs);
eq("intake."+name+".complete_artifact",artifact,plan.transport_artifact);
eq("intake."+name+".target_names",keys(artifact.accepted_targets),extras[name].slice().sort());
eq("intake."+name+".target_count",receipt.accepted_target_count,extras[name].length);
eq("intake."+name+".reused",receipt.reused_existing_pair_count,622);
eq("intake."+name+".parent_status",receipt.parent_master_status,masters[name].status);
for(const f of["compilers_invoked","checkers_invoked","graph_queries_invoked","new_mathematical_results_in_this_intake"])eq("intake."+name+"."+f,receipt[f],0);
eq("intake."+name+".original_bytes",receipt.all_original_bytes_unchanged,true);
eq("intake."+name+".original_map",artifact.baseline_modules_sha256,pin("Original622Map").sha256);
eq("intake."+name+".master",artifact.execution_sha256,pin(name+"Master").sha256);
for(const n of extras[name]){
const t=artifact.accepted_targets[n],r=map[n];
eq("intake."+name+"."+n+".source",t.source_sha256,r.source_sha256);
eq("intake."+name+"."+n+".object",t.object_sha256,r.object_sha256);
eq("intake."+name+"."+n+".receipt",t.receipt_sha256,r.provenance.target_receipt_sha256);
}
}
const ca=J("CropAdmission"),na=J("Native9Admission"),pa=J("Phase8Admission");
eq("admission.Crop.status",ca.status,"ADMITTED_EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP_ONLY");
eq("admission.Crop.tuple",ca.actual_tuple,tuples.Crop);
for(const [f,n]of[["modules","CropMap"],["intake_receipt","CropReceipt"],["source_plan","CropPlan"],["proof_acceptance","CropProof"]])eq("admission.Crop."+f,core(ca[f]),core(pin(n)));
eq("admission.Native9.status",na.status,"ADMITTED_DISTINCT_NATIVE9_DERIVED625_CONTEXT_NO_NEW_PROOF");
eq("admission.Native9.tuple",na.actual_input,tuples.Native9);
for(const [f,n]of[["modules","Native9Map"],["intake","Native9Receipt"],["source_plan","Native9Plan"]])eq("admission.Native9."+f,core(na[f]),core(pin(n)));
eq("admission.Native9.proof",core(na.accepted_native9.root),core(pin("Native9Proof")));
eq("admission.Phase8.status",pa.status,"ACTUAL623_ACCEPTED_ORIGINAL622_PLUS_PREVIOUSLY_STRICTLY_ACCEPTED_PHASE8");
for(const [f,n]of[["modules","Phase8Map"],["receipt","Phase8Receipt"],["source_plan","Phase8Plan"]])eq("admission.Phase8."+f,core(pa.actual_input[f]),core(pin(n)));
eq("admission.Phase8.proof",pa.established_acceptance_reused.root_git_blob,pin("Phase8Proof").git_blob);
eq("admission.Phase8.source",core(pa.established_acceptance_reused.source),core(pin("Source_EightBulkPhaseEightSuffixRestriction")));

const carriers=J("Carriers");
eq("carriers.count",carriers.bindings.length,8);
eq("carriers.nodes",keys(carriers.nodes).length,38);
eq("carriers.no_body_reads",carriers.opaque_body_reads,0);
eq("carriers.no_original_reads",carriers.original_acquisitions,0);
eq("carriers.whole_phase8_uncreated",carriers.whole_Phase8_object_created,false);
for(const [sha,node]of Object.entries(carriers.nodes)){
eq("carriers.node."+sha+".identity",node.sha,sha);
eq("carriers.node."+sha+".complete",node.truncated,false);
eq("carriers.node."+sha+".canonical",integrity.treeHash(node.tree),sha);
}
eq("carriers.whole_count",carriers.bindings.filter(x=>x.kind==="whole-object").length,5);
for(const [i,b]of carriers.bindings.entries()){
let sha=b.root,entry=null;
const path=b.path.split("/");
for(let j=0;j<path.length;j++){
const node=carriers.nodes[sha];ok("carrier."+i+".node."+j,!!node);if(!node)break;
entry=node.tree.find(x=>x.path===path[j]);ok("carrier."+i+".entry."+j,!!entry);if(!entry)break;
if(j<path.length-1){eq("carrier."+i+".directory."+j,entry.type,"tree");sha=entry.sha;}
}
ok("carrier."+i+".found",!!entry);
if(entry){
eq("carrier."+i+".blob",entry.sha,b.expected.git_blob);
eq("carrier."+i+".bytes",entry.size,b.expected.bytes);
eq("carrier."+i+".type",entry.type,"blob");
eq("carrier."+i+".saved_resolution",entry,b.resolved.entry);
}
if(b.kind==="whole-object"){
const spec=specs.find(s=>P+s[0]===b.module);
eq("carrier."+i+".accepted_digest",b.expected.sha256,J(spec[2]).object_sha256);
}
}
const desc=J("Phase8Descriptor");
eq("phase8.parts.count",desc.parts.length,3);
eq("phase8.whole_uncreated",desc.original_member_git_blob_created,false);
eq("phase8.original_size",desc.original_member_bytes,10388048);
eq("phase8.original_digest",desc.original_member_sha256,maps.Phase8[modules[5]].object_sha256);
eq("phase8.original_preserved",desc.all_original_member_bytes_preserved,true);
let offset=0;
for(const [i,part]of desc.parts.entries()){
eq("phase8.part."+i+".offset",part.offset,offset);offset+=part.bytes;
const b=carriers.bindings.find(x=>x.path===part.path);ok("phase8.part."+i+".carrier_present",!!b);
if(b)eq("phase8.part."+i+".binding",b.expected,{git_blob:part.git_blob_sha,sha256:part.sha256,bytes:part.bytes});
}
eq("phase8.parts.coverage",offset,desc.original_member_bytes);
const pub=J("ProfilePublication");
const objects=pub.files.filter(x=>x.path.endsWith("/lib/P196/NeutralNineCap/EightBulkNineIntervalExactProfile.olean"));
eq("profile.object_retained_once",objects.length,1);
if(objects.length===1)eq("profile.object_publication",{git_blob:objects[0].git_blob_sha,sha256:objects[0].sha256,bytes:objects[0].bytes},core(profileRecord.object));
const missing={};
for(const [name,map]of Object.entries(maps)){
missing[name]=modules.filter(n=>!(n in map));
ok("admission."+name+".does_not_cover_six",missing[name].length>0);
eq("admission."+name+".profile_absent",Object.prototype.hasOwnProperty.call(map,modules[4]),false);
}
eq("admission.missing_counts",Object.fromEntries(Object.entries(missing).map(([k,v])=>[k,v.length])),{Crop:5,Native9:3,Phase8:5});
eq("state.frozen_actual627_null",J("State").current_runtime.core624.actual627,null);
const pending=J("ProfilePendingIntakePacket");
eq("route625to627.base",pending.accepted_parent.tuple,tuples.Native9);
eq("route625to627.prefix",pending.scope.accepted_target_order,masters.Profile.completed_targets);
for(const [f,n]of[["accepted_prefix_modules",2],["accepted_prefix_endpoints",5],["original_batch_modules",6],["original_batch_endpoints",18],["expected_successor_pairs",627],["new_proof_invocations",0]])eq("route625to627."+f,pending.scope[f],n);
eq("route625to627.failed_master",pending.scope.original_master_status,"failed");
eq("route625to627.excluded_count",pending.scope.excluded_targets.length,4);
eq("route625to627.excluded_exact",pending.scope.excluded_targets,J("ProfilePlan").target_order.filter(n=>!masters.Profile.completed_targets.includes(n)));
eq("route625to627.no_union",pending.scope.no_other_context_union,true);
for(const f of["actual627_modules","actual627_source_plan","actual627_admission","actual_intake_receipt"])eq("route625to627.authoring_snapshot_null."+f,pending.future[f],null);
const failures=checks.filter(x=>x.status==="FAIL").length;
return{
schema:"e8-head46-accepted-provider-compatibility-verification-v1",
status:failures?"BLOCKED_VERIFICATION_FAILURE":"PASS_COMPLETE_RECORD_COMPATIBILITY_SINGLE_INPUT_ADMISSION_PENDING",
check_count:checks.length,passed:checks.length-failures,failed:failures,checks,
pairwise_complete_overlap:overlaps,toolchain,provider_summary:providers,
accepted_provider_closure:sixClosure,full_logical_closure:headClosure,provider_closures:perProvider,
admitted_tuples:tuples,missing_from_current_maps:missing,
object_retention:{whole:5,parts:3,published_tree_nodes:38,binary_body_reads:0},
missing_named_prerequisites:[
{name:"ACTUAL_SIX_PREFIX_DERIVED627_MODULES_RECEIPT_PLAN_AND_ROOT_ADMISSION",owner:"/root",existing_controller_packet:core(pin("ProfilePendingIntakePacket")),status:"NOT_IN_PROVIDED_ADMITTED_MAPS"},
{name:"EXACT_COPY_ONLY_CROP_AND_PHASE8_EXTENSION_INTO_THE_SAME_ACCEPTED_CONTEXT",owner:"/root",status:"CONTROLLER_AND_ACTUAL_ADMISSION_PENDING",requirements:["Preserve every complete parent record","Bind the separate original masters and target receipts","Require exact compiler and checker identities","Verify retained source and object bytes without proof recompilation or replay","Preserve failed and unreached exclusions","Produce one actual MODULES, receipt, source-plan and packed transport tuple followed by independent root admission"]}
],
boundaries:{source_proofs_reproved:false,compiler_invocations:0,checker_invocations:0,original_acquisitions:0,binary_body_reads:0,local_commit_reads:0,runtime_map_written:false,ref_writes:0,pending_sources_native_accepted:false}
};
}

