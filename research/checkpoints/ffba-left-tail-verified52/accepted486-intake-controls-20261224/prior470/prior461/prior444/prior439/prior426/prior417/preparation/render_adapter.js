
const old=load("accepted417PriorAdapterText"),pins=load("accepted417CloudMetadataPins"),cfg=load("accepted417Config");
const protectedValues=[];let code=old.replace(/\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b/g,s=>{const n=protectedValues.push(s)-1;return "@@PIN_"+n+"@@";});
const labels={"completion26":"completion27","Completion26":"Completion27","completion25":"completion26","Completion25":"Completion26","394":"417","380":"394","364":"380"};
code=code.replace(/completion26|Completion26|completion25|Completion25|394|380|364/g,s=>labels[s]);
code=code.replace(/@@PIN_(\d+)@@/g,(_,n)=>protectedValues[Number(n)]);
const change=(a,b)=>{const count=code.split(a).length-1;if(count!==1)throw Error("replacement count "+count+": "+a);code=code.replace(a,b);};
const set=(name,value)=>{const re=new RegExp("^"+name+" = .*$","m");if(!re.test(code))throw Error("constant absent "+name);code=code.replace(re,name+" = "+JSON.stringify(value));};
set("CONFIG_SHA",pins.config.sha256);set("CORE417_SHA",pins.core.sha256);
set("BASE394_ADAPTER_SHA",cfg.prior394_adapter_sha256);set("GATE_SHA",cfg.cohort.files["gate_receipt.json"].sha256);
set("ARTIFACT_ID",cfg.artifact.id);set("ARTIFACT_BYTES",cfg.artifact.bytes);set("ARTIFACT_SHA",cfg.artifact.sha256);
set("ORIGINAL_BINDINGS_SHA",pins.bindings.sha256);
for(const k of ["PARSER_RELATIVE","BUILDER_RELATIVE"]){const val=old.match(new RegExp("^"+k+" = '([^']+)'","m"))[1];set(k,"prior394/"+val);}
change('CONFIG["run"] == 51719063285 and CONFIG["job"] == 159881058905','CONFIG["run"] == 51725989712 and CONFIG["job"] == 159903643805');
change('CONFIG["source_commit"] == "497da5c5c78ecca84a68b4b003f41da006f919de"','CONFIG["source_commit"] == "3fb694b56e9be4da66997ac0101216a537a6b74a"');
change("len(CONFIG['prior394_files']) == 449","len(CONFIG['prior394_files']) == 515");
change('len(CONFIG["prior_history_members"]) == 2860','len(CONFIG["prior_history_members"]) == 3151');
change('len(COHORT["files"]) == 181','len(COHORT["files"]) == 158');
change('== (28, 49, 14, 24, 6, 8)','== (28, 56, 23, 48, 2, 3)');
let start=code.indexOf("def validate_source_tree("),end=code.indexOf("def load_cohort_controls(",start);
code=code.slice(0,start)+load("accepted417ValidateSourceTreeText")+code.slice(end);
start=code.indexOf("    peer_prefix = ");end=code.indexOf('    static = data["actual_hosted_static_validation.json"]',start);
if(start<0||end<start)throw Error("wrapper boundaries");code=code.slice(0,start)+load("accepted417WrapperContractText")+code.slice(end);
const replacements=[
['len(control_members) == 16','len(control_members) == 18'],
['manifest["endpoint_audit_count"] == 49','manifest["endpoint_audit_count"] == 56'],
['manifest["total_module_count"] == 408','manifest["total_module_count"] == 422'],
['sum(len(r["endpoints"]) for r in targets) == 49','sum(len(r["endpoints"]) for r in targets) == 56'],
['len(derived_roots) == tree["new_registry_roots"] == 9','len(derived_roots) == tree["new_registry_roots"] == 6'],
['plan["new_modules"] == 28 and plan["new_endpoints"] == 49','plan["new_modules"] == 28 and plan["new_endpoints"] == 56'],
['"new_modules":28, "new_endpoints":49},','"new_modules":28, "new_endpoints":56},'],
['review["accepted_context"][\'completion26\']["new_original_passes"] == 16','review["accepted_context"][\'completion26\']["new_original_passes"] == 14'],
['review["accepted_context"][\'completion26\']["new_original_endpoint_audits"] == 33','review["accepted_context"][\'completion26\']["new_original_endpoint_audits"] == 24'],
['== (394, 28, 49, 20)','== (394, 28, 56, 17)'],
['len(review["accepted_direct_dependencies"]) == 20','len(review["accepted_direct_dependencies"]) == 17'],
['== (610, 154, 449, 394, 28, 49, 20)','== (651, 129, 515, 394, 28, 56, 17)'],
['gate["new_objects_checked"] == 14 and gate["endpoint_audits_checked"] == 24','gate["new_objects_checked"] == 23 and gate["endpoint_audits_checked"] == 48'],
['gate["requested_endpoint_audits"] == 49','gate["requested_endpoint_audits"] == 56'],
['sum(len(r["endpoints"]) for r, _ in passed) == 24','sum(len(r["endpoints"]) for r, _ in passed) == 48'],
['core["individual_passes"] == 14 and core["individual_endpoint_audits"] == 24','core["individual_passes"] == 23 and core["individual_endpoint_audits"] == 48'],
['bindings["published_source_file_count"] == 154 and bindings["published_peer_review_files"] == 31','bindings["published_source_file_count"] == 129 and bindings["published_peer_review_files"] == 42'],
['len(bindings["accepted_new_modules"]) == 14','len(bindings["accepted_new_modules"]) == 23'],
['"individual_passes":14, "individual_endpoint_audits":24,','"individual_passes":23, "individual_endpoint_audits":48,'],
['"individual_passes_reused":14, "individual_endpoint_audits_preserved":24,','"individual_passes_reused":23, "individual_endpoint_audits_preserved":48,'],
['"original_failed_targets_preserved":6, "original_blocked_targets_preserved":8,','"original_failed_targets_preserved":2, "original_blocked_targets_preserved":3,'],
["'preserved_prior394_history_files':2860","'preserved_prior394_history_files':3151"],
['"preserved_current_source_files":154','"preserved_current_source_files":129'],
['"preserved_current_control_files":16','"preserved_current_control_files":18'],
['"supplemental_git_activation_files":31','"supplemental_git_activation_files":42']
];
for(const [a,b] of replacements)change(a,b);
const hash=Function("s",load("environmentRecoverySha256Source")+";return {sha256:sha256(s),bytes:utf8(s).length}")(code);
store("accepted417AdapterText",code);store("accepted417AdapterRenderReport",{schema:"p196-accepted417-adapter-source-render/v1",status:"SOURCE_RENDERED_CLOUD_ONLY_NATIVE_AST_AND_METADATA_VALIDATION_PENDING",before_sha256:"e93d59dfdbf9fc3c283cd80262fd15ad84f08dcfae3a054d2ba19df36252daa7",after:hash,explicit_scope_replacements:replacements.length,source_tree_contract:"ACTUAL27_ALL_SELECTED_PROOF_CHECKS_CHECKER_CALLS_NUMERIC_QUERIES",peer_contract:"ACTUAL27_CANDIDATE_PINS_SCOPE_ORIGINAL_BOUNDARY_PROOF_STATUS_AND_LOCAL_CONTEXT",proof_calls:0,prepare_calls:0,read_intake_calls:0,adapter_imports:0});
text(load("accepted417AdapterRenderReport"));
