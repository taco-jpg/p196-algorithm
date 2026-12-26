
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed"),files=load("UniversalPayloadPrecheck"),spec=JSON.parse(files["input.json"]);
const report=load("UniversalAuthorStaticReportPartial");
function A(ok,name){if(!ok)throw Error("Static check failed: "+name);report.checks.push({name,passed:true});}
function E(a,b,name){A(canon(a)===canon(b),name);}
const c=load("UniversalDependencyClassification"),centers=spec.center_batch_acceptances,phase=spec.phase5_core_acceptances[0];
const graph={
 [cfg.module]:spec.modules[0].imports,[cfg.foundation]:[],
 [cfg.nine]:spec.nine_tail_acceptances[0].expected_imports,
 [cfg.mirror]:spec.mirrored_acceptances[0].expected_imports,
 [cfg.mirror_center]:centers[0].expected_imports,[cfg.ordinary_center]:centers[1].expected_imports,
 [cfg.phase]:phase.expected_imports
};
const closure=new Set(),todo=[cfg.module];while(todo.length){const m=todo.pop();if(closure.has(m))continue;A(Array.isArray(graph[m]),"Declared original import graph entry "+m);closure.add(m);todo.push(...graph[m]);}
E([...closure].sort(),[cfg.module,...c.semantic].sort(),"Exact target plus four semantic dependency closure");
A(closure.size===5,"Semantic closure count five");
A(c.restoration.every(x=>!closure.has(x)),"Both original-context imports outside semantic closure");
E(Object.keys(spec.expected_all_dependencies).sort(),[...c.semantic,...c.restoration].sort(),"Six old identities exactly semantic plus restoration-only");
E(Object.keys(graph).sort(),[...closure,...c.restoration].sort(),"Seven staged modules exactly accounted");
for(const[k,v]of Object.entries({project_import_closure_count:5,staged_project_module_count:7,old_module_count:6,new_native_processes:3,old_native_processes:0}))E(spec.scope[k],v,"Exact scope "+k);
E(spec.scope.staged_provenance_only,c.restoration,"Scope labels provenance-only original context");
E(spec.semantic_dependency_modules,c.semantic,"Input semantic classification exact");
E(spec.restoration_only_modules,c.restoration,"Input restoration classification exact");
const prep=files["prepare_packet.py"],driver=files[cfg.driver],publisher=files["publish_evidence.py"],adapter=files["adapters/restore_center_batch_acceptances.py.txt"];
const originalContext=prep.indexOf("    original_center_dependencies = dict(dependencies)");
const centerCall=prep.indexOf("(restore_center_batch_acceptances, original_center_dependencies)",originalContext);
const phaseCall=prep.indexOf("(restore_phase5_core_acceptance, original_foundation_dependencies)",originalContext);
const union=prep.indexOf('dependencies == spec["expected_all_dependencies"] and len(dependencies) == 6',originalContext);
A(originalContext>0&&centerCall>originalContext&&phaseCall>centerCall&&union>phaseCall,"Prepare ordered context capture and restoration union");
A(prep.includes('original_center_dependencies == spec["expected_center_original_dependencies"]'),"Prepare exact original center context guard");
A(prep.includes('for restore in [restore_nine_tail_acceptance, restore_mirrored_acceptance]'),"Both original one-context imports copied first");
A(prep.includes('"semantic_dependency_modules": spec["semantic_dependency_modules"]'),"Prepared control retains semantic classification");
A(prep.includes('"restoration_only_modules": spec["restoration_only_modules"]'),"Prepared control retains original-context-only classification");
A(driver.includes('COPIED_NATIVE = '+JSON.stringify(c.copied)),"Driver full copied-native module list");
A(driver.includes('SEMANTIC_DEPENDENCIES = '+JSON.stringify(c.semantic)),"Driver literal semantic old module list");
A(driver.includes('RESTORATION_ONLY = '+JSON.stringify(c.restoration)),"Driver literal provenance-only module list");
A(driver.includes('closure == set(MODULES) | set(SEMANTIC_DEPENDENCIES) and len(closure) == 5'),"Driver computed semantic closure equality");
A(driver.includes('not (closure & set(RESTORATION_ONLY))'),"Driver restoration semantic disjointness");
A(driver.includes('set(sources) == closure | set(RESTORATION_ONLY) and len(sources) == 7'),"Driver staged closure exact union");

for(const s of [
 'and pin["required_restoration_mode"] == "ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"',
 'pin["original_batch_index"] == original_index',
 'pin["original_dependencies"] == original_dependencies',
 'pin["original_module_order"] == expected_modules',
 'origin == shared_origin',
 'root_result["accepted_modules"][original_index] == root_entry',
 'len(expected_prior) == original_index',
 'pin["expected_prior_targets"] == expected_prior',
 'pin["prior_target_module_indices"] == list(range(original_index))',
 'reuse["accepted_prior_targets"] == expected_prior',
 'record == result["records"][stage_index]',
 'record["input_object_sha256"] == result["object_sha256"]',
 'helper.NATIVE_PROCESSES == 0'
])A(adapter.includes(s),"Center adapter mandatory guard "+s);
A(adapter.indexOf("        accepted_prefix.append(")>adapter.indexOf("require(helper.parse_axioms("),"Prefix appended only after complete original stage and axiom validation");
A(adapter.includes('len(restored) == len(accepted_prefix) == 2'),"Both original center objects required");
A(!adapter.includes("run_stage(")&&!adapter.includes("subprocess.run("),"New center adapter performs no native or direct subprocess call");
A(!files["adapters/restore_phase5_core_acceptance.py.txt"].includes("run_stage("),"Phase copy adapter performs no proof run");
E((driver.match(/h\.run_stage\(/g)||[]).length,3,"Only original three native stage calls in driver");
A(driver.includes('h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"'),"One-target native total three guard");
A(driver.includes('"status": "ONE_MODULE_ONE_ENDPOINT_PASS"'),"Driver complete singleton status");
A(publisher.includes('if status == "ONE_MODULE_ONE_ENDPOINT_PASS":'),"Publisher singleton completion validation");
A(publisher.includes('len(accepted) == 1 and sum(len(row["endpoints"]) for row in accepted) == 1'),"Publisher complete singleton endpoint count");
A(publisher.includes('                    and result["native_processes"] == 3'),"Publisher exact native total three");
A(publisher.includes('helper.NATIVE_PROCESSES == 0'),"Publication helper cannot launch proofs");
A(prep.includes('with dest.open("xb") as handle:'),"Accepted source and object write-once guards retained");
A(files["workflow.template.yml"].split("__PAYLOAD_MANIFEST_SHA256__").length-1===1,"Exactly one workflow manifest placeholder");
A(files["workflow.template.yml"].includes("branches: ["+cfg.branch+"]"),"Workflow exact new branch filter");
A(files["workflow.template.yml"].includes("'"+cfg.directory+"/**'"),"Workflow exact new packet path filter");
A(files["workflow.template.yml"].includes("'"+cfg.workflow_path+"'"),"Workflow self path filter");
A(files["workflow.template.yml"].includes("one full imported type audit"),"Workflow exact full1 label");
A(!files["workflow.template.yml"].includes("two frozen")&&!files["workflow.template.yml"].includes("two explicit"),"No obsolete multi-target workflow label");
for(const [p,body]of Object.entries(files)){
 A(!p.startsWith("/")&&!p.split("/").some(x=>["",".",".."].includes(x))&&!p.includes("\\"),"Safe payload path "+p);
 A(typeof body==="string","Complete raw text body "+p);
}
report.check_count=report.checks.length;
report.scope=spec.scope;report.roles=load("UniversalRoles");
report.corrected_before_freeze={kind:"REVERSIBLE_RECIPE_DISAMBIGUATION",executable_byte_changes:0,description:"The derivation recipes use full context and non-overlapping order so every inverse has an exact count. Executable bytes were unchanged by this recipe correction."};
store("UniversalAuthorStaticReport",report);
return {status:report.status,checks:report.check_count};
