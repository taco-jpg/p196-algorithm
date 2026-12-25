// Metadata comparisons only. Immutable text records, SHA256 and UTF-8 helpers are supplied by the caller.
export const validate = function validateRankExactnessPreparation(files,H,U){
 const checks=[],ok=(v,k)=>checks.push({check:k,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ordered=x=>Object.fromEntries(Object.entries(x).sort(([a],[b])=>a.localeCompare(b))),seteq=(a,b)=>eq([...a].sort(),[...b].sort());
 const c=JSON.parse(files["dependency_contract.unbound.json"]),inv=JSON.parse(files["harness/import_inventory.unbound.json"]),inputs=JSON.parse(files["harness/execution_inputs.unbound.json"]),ep=JSON.parse(files["harness/endpoint_plan.json"]),plan=JSON.parse(files["first_compile_plan.unbound.json"]),drv=JSON.parse(files["harness_derivation.json"]),base=JSON.parse(files["history/accepted_rank/execution_inputs.json"]),review=JSON.parse(files["source_api_review.json"]);
 ok(H(files["ProfileRankExactness.lean.txt"])===c.source_sha256&&U(files["ProfileRankExactness.lean.txt"]).length===3987,"unchanged reviewed source bytes");
 ok(review.status==="PASS_PROFILE_RANK_EXACTNESS_SOURCE_API_UNCOMPILED"&&eq(ep.endpoints,review.endpoints)&&ep.namespace===review.namespace,"reuse completed exact source/API review and three endpoint metadata");
 ok(ep.endpoint_count===3&&ep.module===c.module&&inv.module===c.module&&inputs.module===c.module,"sole exact target");
 ok(H(files["source_api_review.json"])===c.source_api_review.sha256&&H(files["harness/import_inventory.unbound.json"])===inputs.import_inventory_sha256,"source and inventory pins");
 let raw=files["history/accepted_rank/compile_new_module.py.txt"];
 ok(H(raw)===drv.parent.sha256&&U(raw).length===drv.parent.bytes&&drv.operation_count===6&&drv.edits.length===6,"exact original successful Rank harness and six edits");
 for(let i=0;i<drv.edits.length;i++){const e=drv.edits[i];ok(H(raw)===e.before_sha256&&U(raw).length===e.before_bytes,"edit input "+i);const at=[];let pos=0;while((pos=raw.indexOf(e.old,pos))!==-1){at.push(pos);pos+=e.old.length;}ok(eq(at,e.positions)&&at.length===e.count,"literal positions "+i);const out=raw.split(e.old).join(e.new);ok(H(out)===e.after_sha256&&U(out).length===e.after_bytes,"edit output "+i);let back=out;for(let j=e.result_positions.length-1;j>=0;j--){const k=e.result_positions[j];ok(back.slice(k,k+e.new.length)===e.new,"inverse slice "+i+"/"+j);back=back.slice(0,k)+e.old+back.slice(k+e.new.length);}ok(back===raw,"exact inverse "+i);raw=out;}
 ok(raw===files["harness/compile_new_module.py.template"]&&H(raw)===drv.output.sha256&&H(raw)===plan.harness_template_sha256,"exact six-edit output");
 ok((raw.match(/__ACTUAL_EXECUTION_INPUTS_SHA256__/g)||[]).length===1&&raw.includes('extra["status"]!="FROZEN_ACCEPTED_IMPORTS_ONLY"'),"single unresolved input pin and unchanged accepted-only guard");
 ok(!Object.hasOwn(files,"harness/compile_new_module.py")&&!Object.hasOwn(files,"harness/execution_inputs.json")&&inputs.status==="UNBOUND_PENDING_RANK_DEPTH_OFFICIAL_ACCEPTANCE","no executable populated boundary");
 ok(raw.includes('if args.module not in {"'+c.module+'"}')&&raw.includes('if not 1<=args.seconds<=1200')&&raw.includes('if not 1<=args.stack_kib<=262144')&&raw.includes('"-j1"')&&raw.includes('"-DwarningAsError=true"'),"target allowlist and strict caps retained");
 const originalBase=Object.fromEntries(base.protected_files.map(r=>[r.path,r.sha256])),known=new Map(Object.entries(originalBase)),closures={};
 ok(base.protected_files.length===819&&Object.keys(originalBase).length===819,"original819 unique protections");
 const dependencyRows=new Map(inv.modules.map(r=>[r.module,r])),common=[];
 for(const key of["rank","depth"]){
  const d=c.dependencies[key],rc=JSON.parse(files["reference/"+key+"_original_compile_receipt.json"]),rp=JSON.parse(files["reference/"+key+"_original_compiled_only_report.json"]),rr=JSON.parse(files["reference/"+key+"_root_compiled_only_review.json"]);
  ok(H(files["reference/"+key+"_original_compile_receipt.json"])===d.compile_receipt.sha256&&H(files["reference/"+key+"_original_compiled_only_report.json"])===d.compiled_only_report.sha256&&H(files["reference/"+key+"_root_compiled_only_review.json"])===d.root_compiled_review.sha256,"genuine raw metadata pins "+key);
  ok(rc.status==="COMPILER_SUCCESS"&&rc.returncode===0&&rc.source_sha256===d.source.sha256&&rc.object_sha256===d.object.sha256&&rc.object_bytes===d.object.bytes&&rc.protected_inputs_unchanged===true&&eq(ordered(rc.protected_inputs_before),ordered(rc.protected_inputs_after)),"original successful compiled object "+key);
  const targetRow=dependencyRows.get(d.module),expected={...originalBase,[c.project_root.split("/profile_rank_exactness/")[0]+"/"+targetRow.source]:d.source.sha256};
  ok(Object.keys(rc.protected_inputs_before).length===820&&eq(ordered(expected),ordered(rc.protected_inputs_before)),"exact original820 map "+key);
  for(const[p,h]of Object.entries(rc.protected_inputs_before)){ok(!known.has(p)||known.get(p)===h,"compile union no conflict "+key+" "+p);known.set(p,h);}
  const objectPath=c.project_root.split("/profile_rank_exactness/")[0]+"/"+targetRow.object;ok(!known.has(objectPath)||known.get(objectPath)===d.object.sha256,"object union no conflict "+key);known.set(objectPath,d.object.sha256);
  closures[key]=rp.complete_closure;ok(Object.keys(closures[key]).length===80&&rp.object_sha256===d.object.sha256&&rp.object_bytes===d.object.bytes,"actual original80 closure "+key);
  for(const n of["official_primary","official_receipt","official_invocation","official_kernel_log","official_audit_query","official_audit_log","independent_actual_acceptance_review","complete_official_protection_map"])ok(d[n]===null,"official evidence unresolved "+key+" "+n);
  ok(d.status==="GENUINE_COMPILED_ONLY_OFFICIAL_ACCEPTANCE_PENDING"&&d.required_official_endpoint_count===(key==="rank"?3:8),"pending3/8 official endpoint scope "+key);
 }
 for(const [module,pair]of Object.entries(closures.rank)){if(Object.hasOwn(closures.depth,module)){common.push(module);ok(eq(pair,closures.depth[module]),"common original pair "+module);}}
 ok(common.length===79,"79 common accepted dependencies");
 const union={...closures.rank};for(const[m,p]of Object.entries(closures.depth)){ok(!Object.hasOwn(union,m)||eq(union[m],p),"compiled dependency union identity "+m);union[m]=p;}
 ok(Object.keys(union).length===81&&inv.modules.length===81&&dependencyRows.size===81&&seteq(Object.keys(union),dependencyRows.keys()),"81 actual dependency union");
 for(const row of inv.modules)ok(eq(union[row.module],{source:row.source_sha256,object:row.object_sha256}),"inventory source/object "+row.module);
 ok(known.size===823,"819 plus two original source pins and two objects equals823");
 for(const a of c.known_evidence_aliases){ok(!known.has(a.path)||known.get(a.path)===a.sha256,"evidence alias conflict "+a.path);known.set(a.path,a.sha256);}
 known.set(c.project_root+"/source_api_review.json",c.source_api_review.sha256);
 const protectedMap=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256]));
 ok(known.size===832&&inputs.known_protected_file_count===832&&inputs.protected_files.length===832&&eq(ordered(Object.fromEntries(known)),ordered(protectedMap)),"complete832 known protection entries");
 const graph=inv.complete_source_import_graph,seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const dep of graph[m]||[]){ok(Object.hasOwn(graph,dep),"closed import graph "+m+" -> "+dep);walk(dep);}}walk(c.module);
 ok(seen.size===82&&Object.keys(graph).length===82&&seteq(seen,[...Object.keys(union),c.module]),"exact82 target closure without an extra import");
 ok(eq(inv.direct_p196_imports,[c.dependencies.rank.module,c.dependencies.depth.module])&&eq(graph[c.module],inv.direct_p196_imports),"two genuine direct dependency modules only");
 ok(inv.accepted_dependency_modules===79&&inv.compiled_pending_official_modules===2&&inv.actual_accepted_dependency_count_after_binding===null,"current accepted versus prospective dependency counts separated");
 ok(inputs.complete_actual_protected_file_count===null&&plan.complete_actual_protection_entries===null&&c.counts.actual_official_protection_union===null,"full future official protection count not invented");
 for(const k of["actual_execution_inputs_sha256","actual_harness_sha256","rank_official_acceptance","depth_official_acceptance","independent_compile_boundary_review","independent_hosted_review","run_id","job_id","source_commit","artifact_id","compile_receipt","target_object","official_acceptance"])ok(plan[k]===null,"future binding absent "+k);
 for(const [key,file]of [["endpoint_plan_sha256","harness/endpoint_plan.json"],["harness_template_sha256","harness/compile_new_module.py.template"],["unbound_inputs_sha256","harness/execution_inputs.unbound.json"],["unbound_inventory_sha256","harness/import_inventory.unbound.json"],["dependency_contract_sha256","dependency_contract.unbound.json"]])ok(plan[key]===H(files[file]),"unbound plan exact file "+key);
 ok(plan.first_compile_seconds===60&&plan.maximum_compile_seconds===1200&&plan.stack_kib===262144&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.warnings_as_errors===true,"original bounded compiler resources");
 return {schema:"p196-profile-rank-exactness-source-preparation-metadata-checks-v1",status:checks.every(r=>r.pass)?"PASS_UNBOUND_SOURCE_METADATA_PREPARATION":"FAIL_PREPARATION_METADATA",checks_passed:checks.filter(r=>r.pass).length,failures:checks.filter(r=>!r.pass),checks,source_API_review_repeated:false,AST_calls:0,subject_program_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,controls:0,native_queries:0,ref_changes:0};
};
