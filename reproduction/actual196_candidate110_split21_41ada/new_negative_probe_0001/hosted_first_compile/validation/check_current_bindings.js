return function checkNewNegativeCurrentBindings(input,H) {
"use strict";
const raw=input.raw,files=input.files,c=input.config,checks=[];
const read=p=>JSON.parse(raw[p]),canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
function check(name,pass,detail=null){checks.push({name,pass:pass===true,detail});}
const p=read("plan.json"),r=read("requirements.json"),x=read("compile_source/harness/execution_inputs.json"),iv=read("compile_source/harness/import_inventory.json");
const ix=read("checkout_payload_index.json"),tr=read("checkout_transport_contract.json"),ct=read("compile_source/first_compile_contract.json");
const deps=read("dependency_binding.json"),ac=read("acceptance_contracts.json"),ep=read("compile_source/harness/endpoint_plan.json");
const sh=read("expected_official_protection_shape.json"),dc=read("owned_decoder/binding_contract.json"),ex=read("stdout_export_contract.json"),intake=read("original_intake_contract.json");
const co=raw["run_first_compile.py"],guard=raw["require_actual_dependencies.py"],install=raw["install_new_source.py"],restore=raw["restore_inputs.py"],ha=raw["compile_source/harness/compile_new_module.py"],ow=raw["official/run_same_object.py"],oh=raw["official/replay_owned_module.py"],dec=raw["owned_decoder/decode_owned_original.js"],prod=raw["print_retained_diagnostics.py"];
const sha=path=>files[path].sha256,ctPin=files["compile_source/first_compile_contract.json"],source=files["compile_source/"+c.target.short_name+".lean.txt"];
const direct=["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"];
check("current source exact accepted corrected identity",eq({bytes:source.bytes,sha256:source.sha256,git_blob:source.git_blob},c.target.source));
check("all selected current raw input identities",Object.keys(raw).every(path=>files[path]&&eq(H.pinText(raw[path]),{bytes:files[path].bytes,sha256:files[path].sha256,git_blob:files[path].git_blob})));
check("three public endpoint names match module namespace",eq(p.endpoints,c.target.endpoints)&&eq(ep.endpoints.map(e=>e.qualified_name),c.target.endpoints)&&p.module===c.target.module&&ep.namespace===c.target.namespace);
check("current13 imported modules14target closure",iv.modules.length===13&&new Set(iv.modules.map(z=>z.module)).size===13&&iv.accepted_dependency_modules===13&&iv.required_dependency_modules===13&&iv.pending_full_dependency_modules===0&&iv.prospective_total_module_closure===14&&eq(iv.direct_p196_imports,direct));
check("same exact thirteen accepted donor rows retained",eq(iv.modules,input.donor_inventory.modules));
check("runtime and source inventory agree",eq(iv.modules,read("reference/accepted_source_inventory.json").modules));
const before=input.donor_requirements.destinations.filter(z=>!z.path.includes("/candidate110_seven_cell/"));
const current=new Map(r.destinations.map(z=>[z.path,z]));
check("all28 accepted pair and tool destinations retained",before.length===28&&before.every(z=>eq(current.get(z.path),z)));
check("exact35 destination and content identities",r.required_paths===35&&r.distinct_payloads===35&&r.destinations.length===35&&current.size===35&&Object.keys(r.contents).length===35&&r.destinations.every(z=>r.contents[z.content_key]?.sha256===z.sha256&&r.contents[z.content_key]?.bytes===z.bytes));
check("requirements byte totals from exact current data",r.required_bytes===r.destinations.reduce((n,z)=>n+z.bytes,0)&&r.unique_bytes===Object.values(r.contents).reduce((n,z)=>n+z.bytes,0));
const projected=r.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})).sort((a,b)=>a.path.localeCompare(b.path));
check("complete current fixture equals restoration data",eq([...x.protected_files].sort((a,b)=>a.path.localeCompare(b.path)),projected)&&x.protected_files.length===35);
check("no target object in restoration",r.new_target_object_in_inputs===false&&r.destinations.every(z=>!z.path.endsWith("/"+c.target.short_name+".olean")));
check("source/API and exact same runtime current bindings",r.compile_preparation_commit===c.target.source_commit&&eq(r.runtime,p.runtime)&&p.Root_source_API_commit===c.current_Root_source_API.commit&&p.source_api_review_commit===c.independent_source_API.commit);
const peer=read("compile_source/independent_source_API_review.json"),root=read("reference/current_Root_source_API_review.json");
const badPeer=Object.entries(ac.source_api.required_fields).filter(([k,v])=>!eq(peer[k],v)).map(([k])=>k);
const badRoot=Object.entries(ac.Root_source_api.required_fields).filter(([k,v])=>!eq(root[k],v)).map(([k])=>k);
check("actual current independent source consumer selectors",badPeer.length===0,badPeer);
check("actual current Root source consumer selectors",badRoot.length===0,badRoot);
check("Root independent selector schema matches guard",guard.includes("root_review['independent']['commit']")&&guard.includes("root_review['compiler_calls'] == 0")&&root.independent.commit===p.source_api_review_commit&&root.independent.record.sha256===p.source_api_review_sha256);
check("source API required descriptors have exact three keys",eq(Object.keys(ac.source_api.actual_review).sort(),["bytes","path","sha256"])&&eq(Object.keys(ac.Root_source_api.actual_review).sort(),["bytes","path","sha256"])&&eq(ac.source_api.actual_review,deps.source_api_review)&&eq(ac.Root_source_api.actual_review,deps.Root_source_api_review));
check("old accepted import receipt schema remains exact",read("accepted_imports.json").schema==="p196-candidate110-seven-cell-accepted-imports-v1"&&ha.includes("p196-candidate110-seven-cell-accepted-imports-v1")&&guard.includes("p196-candidate110-seven-cell-accepted-imports-v1"));
const gitRows=Object.values(r.contents).filter(z=>z.kind==="git_blob").map(z=>({sha256:z.sha256,git_blob:z.blob,bytes:z.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
check("all20 checkout rows match actual requirements",gitRows.length===20&&eq([...ix.entries].sort((a,b)=>a.sha256.localeCompare(b.sha256)),gitRows));
check("checkout tree index plan and transport agree",ix.git_tree===p.checkout_payload_tree&&tr.checkout.git_tree===p.checkout_payload_tree&&tr.checkout.unique_payloads===20&&tr.checkout.index.sha256===sha("checkout_payload_index.json"));
check("checkout total and maximum computed exactly",p.checkout_payload_count===20&&p.checkout_payload_bytes===gitRows.reduce((n,z)=>n+z.bytes,0)&&p.checkout_maximum_payload_bytes===Math.max(...gitRows.map(z=>z.bytes))&&ix.direct_content_bytes===p.checkout_payload_bytes);
check("checkout requirements origin is current",ix.origin_requirements.sha256===sha("requirements.json")&&ix.origin_requirements.bytes===files["requirements.json"].bytes);
for(const [symbol,path]of [["REQUIREMENTS_SHA","requirements.json"],["ORIGINAL_REQUIREMENTS_SHA","requirements.json"],["CHECKOUT_INDEX_SHA","checkout_payload_index.json"]])check("restorer current digest literal "+symbol,restore.includes(symbol+" = '"+sha(path)+"'"));
check("restorer exact index-size tree sum and maximum guards",restore.includes("CHECKOUT_INDEX_BYTES = "+files["checkout_payload_index.json"].bytes)&&restore.includes("CHECKOUT_TREE = '"+p.checkout_payload_tree+"'")&&restore.includes("== "+p.checkout_payload_bytes)&&restore.includes("== "+p.checkout_maximum_payload_bytes));
check("restorer namespace and requirements destination origin",restore.includes("candidate110_new_negative22/first_compile/hosted_first_compile")&&r.new_runtime_destination==="candidate110_new_negative22/first_compile/hosted_runtime");
check("harness pins the current complete fixture",ha.includes(sha("compile_source/harness/execution_inputs.json"))&&ct.execution_inputs_sha256===sha("compile_source/harness/execution_inputs.json"));
check("installer pins exact current compile contract",install.includes("==='"+ctPin.sha256+"'")&&install.includes("contract['status']=='"+p.status+"'")&&install.includes("contract['source_boundary_commit']=='"+c.target.source_commit+"'"));
check("installer source digest and new namespace exact",install.includes("==='"+c.target.source.sha256+"'")&&install.includes(c.target.short_name+".lean.txt")&&install.includes("contract['protected_paths']==35"));
check("compile contract current program pins",ct.harness_sha256===sha("compile_source/harness/compile_new_module.py")&&ct.inventory_sha256===sha("compile_source/harness/import_inventory.json")&&ct.endpoint_plan_sha256===sha("compile_source/harness/endpoint_plan.json")&&ct.requirements_sha256===sha("requirements.json"));
check("compile contract source peer Root selectors current",ct.source_review_sha256===p.source_api_review_sha256&&ct.Root_source_API_review_sha256===p.Root_source_api_review_sha256&&ct.source_bytes===124099&&ct.source_sha256===source.sha256);
check("compile three-endpoint scope and source print count",ct.endpoint_count===3&&p.endpoint_count===3&&p.target_axiom_print_commands===3&&p.new_target_axiom_print_commands_added===0&&p.target_source_modified_for_audit===false);
check("new compile600 and separate official180 bounds",p.first_timeout_seconds===600&&p.official_timeout_per_step===180&&ct.compiler_timeout_seconds===600&&ct.official_timeout_per_step===180&&p.scheduled_proof_stage_budget_seconds===960&&960<=1200);
check("harness and coordinator compile bound exact",ha.includes('default=600')&&ha.includes('1<=args.seconds<=1200')&&co.includes("cr['timeout_seconds'] == 600")&&co.includes("'--group', GROUP, '--seconds', '600'")&&co.includes("'compile_helper.log', 660,"));
check("official helper wrapper receipt bounds exact",oh.includes("'timeout_per_step':180")&&oh.includes("timeout=180")&&ow.includes("cr['timeout_seconds'] == 600")&&ow.includes("plan['official_timeout_per_step'] == 180")&&ow.includes("rec['timeout_per_step'] == 180")&&co.includes("'official_wrapper.log', 420,"));
check("8GiB single thread262144stack fatalwarnings retained",p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144&&p.warning_as_error===true&&co.includes("'-j1', '-s262144', '-DwarningAsError=true'")&&ha.includes("resource.RLIMIT_AS,(8*1024**3,8*1024**3)"));
check("coordinator final plan literal exact",co.includes("PLAN_SHA = '"+sha("plan.json")+"'")&&co.includes("PROTECTED_COUNT = int('35')"));
check("coordinator status and source bytes current",co.includes("plan['status'] == '"+p.status+"'")&&co.includes("plan['source_bytes'] == 124099")&&co.includes("plan['source_sha256'] == '"+source.sha256+"'"));
check("coordinator direct imports Core-only and field-specific closure",co.includes(JSON.stringify(direct))&&!co.includes("P196.FoldedDFAMonitor.SafetyRows")&&co.includes("inventory['prospective_total_module_closure'] == 14")&&co.includes("len(new_closure) == 14"));
check("coordinator genuine Core guard result exact",co.includes("PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING")&&guard.includes("'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'"));
check("current five mathematical-source custody rows",read("history/parent_source_inventory.json").files.length===5&&co.includes("len(parent_inventory['files']) == 5")&&p.parent_source_files===5);
check("current fresh query exact three endpoints",p.fresh_imported_audit_query==="import "+c.target.module+"\n"+c.target.endpoints.map(z=>"#print axioms "+z+"\n").join(""));
check("official helper reconstructs actual namespace",ow.includes("helper.TARGETS = {NAME: ('NativeRefinements.NewNegativeConstraints0001',")&&ow.includes("helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'")&&ow.includes("SOURCE_BYTES = 124099"));
check("fresh count3 covers keyword invocation and final reports",ow.includes("fresh_endpoint_audits=3")&&ow.includes("'fresh_endpoint_audits': 3")&&co.includes("official['fresh_endpoint_audits'] == 3")&&co.includes("'fresh_endpoint_audits': 3"));
check("official protection shape exact35plus23",sh.original_fixed_count===35&&sh.newly_bound_count===23&&sh.expected_complete_count===58&&eq(sh.original_fixed_files,x.protected_files)&&sh.newly_bound_paths.length===23&&new Set([...sh.original_fixed_files,...sh.newly_bound_paths].map(z=>z.path)).size===58);
check("official wrapper exact35/36/58 executable guards",ow.includes("len(inputs['protected_files']) == int('35')")&&ow.includes("len(original) == int('36')")&&ow.includes("len(before) == int('58')")&&p.prospective_compile_protection_entries===36&&p.prospective_official_protection_entries===58);
const decRoles=[...dec.matchAll(/^\s*\['([^']+)',([A-Z]+\+'[^']*')\],?$/gm)].map(z=>({role:z[1],javascript_path_expression:z[2]}));
const prodRoles=[...prod.matchAll(/^\s*\('([^']+)', ([^,]+), ([A-Za-z]+)\),$/gm)].map(z=>({role:z[1],python_path_expression:z[2],python_root:z[3]}));
check("decoder37ordered literal paths match current contract",decRoles.length===37&&eq(decRoles,dc.roles));
check("producer37ordered literal paths match current contract",prodRoles.length===37&&eq(prodRoles,ex.roles)&&eq(prodRoles.map(z=>z.role),decRoles.map(z=>z.role)));
check("both protocols and frozen resource caps match",prod.includes(dc.protocol)&&dec.includes(dc.protocol)&&dc.maximum_file_bytes===4194304&&dc.maximum_total_bytes===16777216&&dc.chunk_bytes===3072&&dc.maximum_original_utf8_bytes===67108864&&dec.includes("MAX_ORIGINAL_LOG_UTF8_BYTES=67108864"));
check("current producer and decoder identities bound",dc.decoder.sha256===sha("owned_decoder/decode_owned_original.js")&&dc.producer.sha256===sha("print_retained_diagnostics.py")&&intake.decoder.sha256===dc.decoder.sha256&&ex.producer.sha256===dc.producer.sha256);
check("same-object stages leave all target recompiles disallowed",ow.includes("source_recompile")&&p.planned_new_target_compiles===1&&p.planned_same_object_kernel_replays===1&&p.planned_fresh_imported_axiom_audits===1&&p.old_import_compiles===0&&p.old_proof_replays===0);
check("new owned workflow and exact current checkout scope",raw["workflow.yml.draft"].includes("branches: ["+c.branch+"]")&&raw["workflow.yml.draft"].includes("PACKAGE: "+c.new_prefix)&&raw["workflow.yml.draft"].includes("            "+c.target.source_prefix+"\n")&&!raw["workflow.yml.draft"].includes("            reproduction/actual196_candidate110_split21_41ada\n"));
check("Git source hashes remain full40character guards",co.includes("re.fullmatch('[0-9a-f]{40}', head)")&&co.includes("re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent'])"));
check("current actual tuple object and receipts remain null",["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"].every(k=>p[k]===null));
check("decoder actual original reservation is unbound and zero",dc.actual_provider_workspace===null&&dc.actual_source_commit===null&&dc.actual_run_id===null&&dc.actual_job_id===null&&dc.actual_log_sha256===null&&dc.original_log_requests===0&&dc.decoder_invocations===0&&dc.artifact_reads===0);
check("bounded key-order-independent postcustody gate retained",intake.bounded_predecoder_metadata_gate.maximum_headers===2&&intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each===8192&&intake.bounded_predecoder_metadata_gate.kind_key_order_independent===true&&intake.archive_read_budget===0);
check("source-only and no activation authorization",p.source_only===true&&p.execution_authorized===false&&p.target_compiled===false&&p.full_kernel_acceptance===false&&dc.execution_authorized===false);
const bindings=read("activation_dispatch_contract.json").bindings;
check("all27actual dispatch expressions bound to current bytes",bindings.length===27&&new Set(bindings.map(z=>z.field)).size===27&&bindings.every(z=>z.field==="source_manifest_sha256"?z.identity===null:z.identity.sha256===files[z.path].sha256));
check("current source inverse records retained without re-execution",input.derivations.length===10&&input.derivations.every(d=>d.forward_exact&&d.inverse_exact&&d.source_evaluations===0));
function span(t,start,end){const a=t.indexOf(start),b=t.indexOf(end,a+start.length);if(a<0||b<0)return null;return t.slice(a,b);}
const donor=input.donor_decoder,spanSpecs=[
 ["sha256Bytes","function sha256Bytes(input) {","function decodeCandidate"],
 ["encode","  function encode(bytes) {","  function decode(value) {"],
 ["decode","  function decode(value) {","  const ROOT="],
 ["sameObject","  function sameObject(a,b) {","  function header(v) {"],
 ["header","  function header(v) {","  const files="],
 ["whole_UTF8_gate","  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet="]];
const spans=spanSpecs.map(([name,start,end])=>{const a=span(donor,start,end),b=span(dec,start,end);return {name,pass:a!==null&&a===b,donor:a===null?null:H.pinText(a),current:b===null?null:H.pinText(b)};});
for(const row of spans)check("new decoder retains accepted byte span "+row.name,row.pass,row);
return {schema:"p196.new_negative22.current_binding_comparisons.v1",status:checks.every(z=>z.pass)?"PASS_CURRENT_SOURCE_DATA_BINDINGS":"CURRENT_SOURCE_DATA_BINDING_FAILURE",checks,passed:checks.filter(z=>z.pass).length,failed:checks.filter(z=>!z.pass).length,decoder_spans:spans,source_only:true,subject_evaluations:0,old_validator_replays:0,old_physical_reductions:0,compiler_calls:0,proof_calls:0,original_calls:0};};