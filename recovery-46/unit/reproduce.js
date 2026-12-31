return function verifyActual24CI(H,T,sourceRaw) {
 "use strict";
 const S=JSON.parse(sourceRaw),checks=[],models=[];
 function need(ok,name,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("SOURCE_REFUSAL:"+name);}
 function typed(v){if(v===null)return"null";if(Array.isArray(v))return"["+v.map(typed).join(",")+"]";if(typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+typed(v[k])).join(",")+"}";return typeof v+":"+JSON.stringify(v);}
 function equal(a,b){return typed(a)===typed(b);}
 function pin(p){return p&&Number.isInteger(p.bytes)&&p.bytes>=0&&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256);}
 const expectedRoles=["before/config.json","after/config.json","before/workflow.yml","after/workflow.yml","owned24-runner.py","success-receipt.py","literal/public_maintenance.py","literal/process_runtime.py","literal/test_maintenance_preservation_format.py","literal/test-map.json","whole-pairs.json","target/commit.json","target/root.json","target/tools.json","native-tree-hash.js","source-check.js"];
 need(S.schema==="p196.maintained-map-writer.actual24-ci.SOURCE.v1","schema");
 need(S.status==="SOURCE_ONLY_ACTUAL_PYTHON_PENDING","source_only");
 need(equal(S.records.map(r=>r.role),expectedRoles),"complete_record_domain");
 const raw={},pins={};
 for(const record of S.records){
  need(typeof record.complete_utf8==="string","whole_utf8:"+record.role);
  need(pin(record.identity)&&equal(H.pin(record.complete_utf8),record.identity),"whole_identity:"+record.role);
  raw[record.role]=record.complete_utf8;pins[record.role]=record.identity;
 }
 need(pins["before/config.json"].git_blob==="5fbc545371c75de9925c3289f3d6ea568fd93e1b","original_config");
 need(pins["before/workflow.yml"].git_blob==="07117ce1e57fed9b1e8668bb07a903b780d32475","original_workflow");
 need(pins["literal/public_maintenance.py"].git_blob==="23c99d53bdc4fbd90c038a2b0ab6bfd387933e91","literal_driver");
 need(pins["literal/process_runtime.py"].git_blob==="0b77d79c464f2f2cbd13db85ceb8bf11071d03a6","literal_runtime");
 need(pins["literal/test_maintenance_preservation_format.py"].git_blob==="15e94410bc3f2bbaca8a7b1b4f197d3fa7a264c6","literal_owned24_test");
 need(pins["native-tree-hash.js"].git_blob==="7c61b0606afb01b39dfe75af47094ae04ac83449","literal_native_tree_hasher");
 need(S.execution_authority===null&&S.actual_Python===null&&S.native_acceptance===null&&S.production_DATA===null&&S.CI_actual_candidate===null,"unbound_actual_authority_and_acceptance");
 need(S.original_endpoint_requests===0&&S.ref_writes===0,"no_endpoint_or_ref_actions");
 const before=JSON.parse(raw["before/config.json"]),after=JSON.parse(raw["after/config.json"]);
 need(raw["before/config.json"]===JSON.stringify(before,null,2)+"\n","canonical_original_configuration");
 need(raw["after/config.json"]===JSON.stringify(after,null,2)+"\n","canonical_current_configuration");
 const target={commit:"92f7d90c16841c98aaf2361f38480f0f4df3d129",tree:"72c09ddbd9f9d1e51ce38bcd6747852f90f1379d"};
 need(equal(S.selected_public_target,target)&&equal(after.target,target),"exact_latest_selected_target");
 for(const key of Object.keys(before).filter(k=>!["target","source_pins","commands"].includes(k)))need(equal(before[key],after[key]),"literal_configuration_field:"+key);
 need(equal(Object.keys(before),Object.keys(after)),"configuration_field_domain");
 need(after.mode==="inspect"&&after.remote_writes===false&&after.reviewed_manifest_transformation===false&&equal(after.declared_obsolete_generated_paths,[]),"read_only_inspection_contract");
 need(Object.keys(before.source_pins).length===97&&Object.keys(after.source_pins).length===104,"exact_97_to_104_source_pins");
 const replacements={
  "tools/maintenance_preservation_edits.py":["2e94d4389cc33f08d7077e29c9d8d47259f8d136","8e70af9ab584a690c4db7f83d793d59d25fde22c"],
  "tools/maintenance_preservation_map.py":["734b84c71a6531985d06bf8f00809f8f05648754","057a7f2af7706d6976e18b1e8ed83caa102fb576"],
  "tools/maintenance_history_accounting.py":["19c6d5eaacbf17018ad4600f62966c19ff6446ec","c3830bcb78adc892f0579a94112754f64f857f1d"]
 };
 for(const [path,id]of Object.entries(before.source_pins)){
  if(replacements[path])need(id.git_blob===replacements[path][0]&&after.source_pins[path].git_blob===replacements[path][1],"exact_repaired_source_pin:"+path);
  else need(equal(id,after.source_pins[path]),"literal_existing_source_pin:"+path);
 }
 const additions=["tools/test_maintenance_preservation_format.py","tools/reconcile_consolidated_branches.py","tools/retire_consolidated_branches.py","tools/source_coverage.py","tools/lean_source.py","tools/check_documentation_language.py","tools/registry_fragments.py"];
 need(equal(Object.keys(after.source_pins).filter(k=>!Object.hasOwn(before.source_pins,k)),additions),"exact_seven_added_fixture_pins");
 const commit=JSON.parse(raw["target/commit.json"]),root=JSON.parse(raw["target/root.json"]),tools=JSON.parse(raw["target/tools.json"]);
 need(commit.sha===target.commit&&commit.tree.sha===target.tree,"fresh_commit_root_join");
 need(equal(commit.parents.map(p=>p.sha),["bd502c84a85fe28b05da24314fff71f75452f30c"]),"fresh_sole_parent");
 need(root.sha===target.tree&&root.truncated===false&&root.tree.length===13,"complete_root_provider");
 need(T(H,root.tree).sha===target.tree,"native_root_reconstruction");
 need(tools.sha==="9d07c66fb87aa7ccb50c4a424ee238daa08f6889"&&tools.truncated===false&&tools.tree.length===167,"complete_tools_provider");
 need(T(H,tools.tree).sha===tools.sha,"native_tools_reconstruction");
 need(root.tree.find(e=>e.path==="tools")?.sha===tools.sha,"exact_tools_root_join");
 need(root.tree.find(e=>e.path==="lean")?.sha==="029e3ef7c974ed364520afa92b00bc7d40877398","selected_lean_identity_without_acceptance");
 for(const [path,id]of Object.entries(after.source_pins)){
  need(pin(id),"typed_config_pin:"+path);
  need(path.startsWith("tools/")&&!path.slice(6).includes("/"),"direct_tools_path:"+path);
  const entry=tools.tree.find(e=>e.path===path.slice(6));
  need(entry&&entry.type==="blob"&&["100644","100755"].includes(entry.mode)&&entry.sha===id.git_blob&&entry.size===id.bytes,"whole_provider_git_size_join:"+path);
 }
 const map=JSON.parse(raw["literal/test-map.json"]),fixturePins=Object.fromEntries(map.files.map(r=>[r.path,r.identity]));
 need(map.files.length===14&&map.owned_case_count===24,"literal_fixture_domain");
 for(const row of map.files)need(equal(row.identity,after.source_pins[row.path]),"owned_fixture_config_join:"+row.path);
 need(equal(after.control_pins,before.control_pins),"literal_all_three_control_pins");
 need(equal(after.control_pins["public_maintenance.py"],pins["literal/public_maintenance.py"])&&equal(after.control_pins["process_runtime.py"],pins["literal/process_runtime.py"]),"literal_control_body_joins");
 const expectedDiscovery={stage:"repository-unittest-discovery",argv:["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py","-v"],critical:true};
 need(before.commands.length===1&&equal(before.commands[0],expectedDiscovery),"original_unfiltered_discovery");
 need(after.commands.length===2&&equal(after.commands[1],expectedDiscovery),"literal_unfiltered_discovery_retained");
 need(after.commands[0].stage==="maintained-writer-compact24"&&after.commands[0].critical===true,"owned24_first_required_stage");
 need(equal(after.commands[0].argv.slice(0,4),["python3","-I","-B","-c"])&&after.commands[0].argv.length===6&&after.commands[0].argv[4]===raw["owned24-runner.py"]&&after.commands[0].argv[5]==="<external-evidence>/compact-writer-24.json","exact_embedded_owned_runner_and_output");
 function pythonJSONString(body,name){const re=new RegExp("^"+name+" = json\\.loads\\((\".*\")\\)$","m"),m=body.match(re);if(!m)throw Error("Missing JSON literal "+name);return JSON.parse(JSON.parse(m[1]));}
 const runner=raw["owned24-runner.py"],display=raw["success-receipt.py"];
 need(equal(pythonJSONString(runner,"EXPECTED_INPUTS"),fixturePins),"runner_all_fourteen_exact_inputs");
 const ids=pythonJSONString(runner,"EXPECTED_IDS"),displayIds=pythonJSONString(display,"EXPECTED_IDS");
 const methods=[];let cls=null;
 for(const line of raw["literal/test_maintenance_preservation_format.py"].split("\n")){
  const c=line.match(/^class (\w+)\(unittest\.TestCase\):$/);if(c)cls=c[1];
  const m=line.match(/^    def (test_\w+)\(self\):$/);if(m)methods.push("test_maintenance_preservation_format."+cls+"."+m[1]);
 }
 const sortedMethods=methods.sort();
 need(methods.length===24&&new Set(methods).size===24&&equal(ids,sortedMethods),"exact_loader_sorted_24_method_ids");
 need(equal(displayIds,ids),"display_exact_24_ids");
 const runnerGuards=["stat.S_ISREG(st.st_mode)","st.st_size == expected[\"bytes\"]","st.st_ino","st.st_mtime_ns","found[name] == expected","actual_ids == EXPECTED_IDS and len(actual_ids) == 24","result.wasSuccessful() and result.testsRun == 24","result.started_ids == EXPECTED_IDS and result.passed_ids == EXPECTED_IDS","and not result.errors and not result.failures and not result.skipped","and not result.expectedFailures and not result.unexpectedSuccesses","and before == after == EXPECTED_INPUTS","Path(sys.argv[1]).open(\"xb\")","Whole owned-case receipt readback","P196_COMPACT_WRITER_24_RESULT ","raise SystemExit(0 if complete else 1)"];
 for(const text of runnerGuards)need(runner.includes(text),"owned_runner_guard:"+text);
 need(runner.indexOf("before = inputs()")<runner.indexOf("import test_maintenance_preservation_format as selected")&&runner.indexOf("after = inputs()")>runner.indexOf(".run(suite)"),"whole_input_checks_surround_actual_cases");
 const configLiteral=JSON.stringify(pins["after/config.json"]),targetLiteral=JSON.stringify(target);
 need(display.includes("CONFIG_PIN = "+configLiteral)&&display.includes("TARGET = "+targetLiteral),"success_display_current_pins");
 const guards=["FULL_PUBLIC_DISCOVERY_SUCCESS","EXACT_SUCCESS_TARGET_AND_CONFIG","UNCHANGED_PUBLIC_TREE_AND_NO_NATIVE_CREDIT","EXACT_ELEVEN_PHASE_DOMAIN","ALL_PHASES_SUCCESS_COMPLETE_STREAMS_AND_CLEANUP","EXACT_TWO_SELECTED_COMMANDS","EXACT_SUCCESS_COMMAND","SUCCESS_PHASE_SCOPE","EXACT_SUCCESS_PHASE_RECEIPT","EXACT_ACTUAL_24_COUNT","EXACT_24_IDENTITIES_","ZERO_CASE_EXCEPTION_","ALL_14_INPUTS_UNCHANGED","CASE_INPUT_CONFIG_JOIN_","OWNED_STREAM_DOMAIN","ORIGINAL_STREAM_LIMIT","OWNED_COMPLETE_STREAM_BYTES","OWNED_STREAM_PATH","OWNED_STREAM_WHOLE_IDENTITY","ONE_ACTUAL_24_STDOUT_MARKER","ACTUAL_24_MARKER_COUNT","ACTUAL_24_MARKER_REPORT_JOIN","BOUNDED_24_SUCCESS_PRINT"];
 for(const guard of guards)need(display.includes(guard),"success_receipt_guard:"+guard);
 need(display.includes("type(report.get(\"testsRun\")) is int")&&display.includes("type(report.get(key)) is int")&&display.includes("R.encoded(before) == R.encoded(after)"),"typed_counts_and_full_input_equality");
 need(display.includes('\"unfiltered_repository_discovery\": \"PASS; case count not inferred\"')&&display.includes('\"native_acceptance\": None, \"production_DATA\": None'),"success_scope_qualifications");
 const labels=["001-selected-head","002-selected-tree","003-initial-clean","004-before-tree-inventory","005-maintained-writer-compact24","006-repository-unittest-discovery","007-after-private-index","008-after-stage-working-copy","009-after-write-tree","010-after-exact-diff","011-after-tree-inventory"];
 const lm=display.match(/expected_labels = (\[[\s\S]*?\])/);
 need(lm&&equal(JSON.parse(lm[1]),labels),"exact_success_phase_domain");
 const wf=raw["after/workflow.yml"],oldWf=raw["before/workflow.yml"];
 const pairs=JSON.parse(raw["whole-pairs.json"]);
 need(pairs.pairs.length===2&&equal(pairs.pairs.map(p=>p.steps.length),[6,7]),"two_pairs_thirteen_spans");
 let spanCount=0;
 for(const [i,pair]of pairs.pairs.entries()){
  const role=i===0?"config.json":"workflow.yml",start=raw["before/"+role],end=raw["after/"+role];
  need(/^[\x00-\x7f]*$/.test(start)&&/^[\x00-\x7f]*$/.test(end),"ASCII_byte_coordinates:"+role);
  need(equal(pair.before,H.pin(start))&&equal(pair.after,H.pin(end)),"pair_whole_identities:"+role);
  let cur=start;
  for(const step of pair.steps){
   need(step.coordinate_unit==="UTF8 bytes"&&Number.isInteger(step.offset)&&step.offset>=0,"typed_span_offset:"+role+":"+spanCount);
   need(equal(H.pin(cur),step.whole_before)&&cur.slice(step.offset,step.offset+step.before.length)===step.before,"complete_forward_preimage:"+role+":"+spanCount);
   cur=cur.slice(0,step.offset)+step.after+cur.slice(step.offset+step.before.length);
   need(equal(H.pin(cur),step.whole_after),"complete_forward_afterimage:"+role+":"+spanCount);
   spanCount++;
  }
  need(cur===end,"complete_forward:"+role);
  for(const step of pair.steps.slice().reverse()){
   need(equal(H.pin(cur),step.whole_after)&&cur.slice(step.offset,step.offset+step.after.length)===step.after,"inverse_preimage:"+role+":"+step.label);
   cur=cur.slice(0,step.offset)+step.before+cur.slice(step.offset+step.after.length);
  }
  need(cur===start,"whole_inverse:"+role);
 }
 need(wf.includes("          ref: "+target.commit+"\n")&&!wf.includes(before.target.commit),"workflow_exact_checkout");
 need(wf.includes("'"+pins["after/config.json"].sha256+"' \"$unittest_source\"")&&wf.includes(configLiteral),"workflow_config_identity_joins");
 need(wf.split("      - name: Print authenticated compact24 receipt after full discovery\n")[1]?.startsWith("        if: success()\n        timeout-minutes: 2\n"),"bounded_success_only_step");
 const indented=display.split("\n").map(line=>"          "+line).join("\n").replace(/          $/,"");
 need(wf.includes(indented),"complete_success_display_embedded");
 const preserve="      - name: Preserve complete unit-test results on success or failure\n";
 need(wf.slice(wf.indexOf(preserve))===oldWf.slice(oldWf.indexOf(preserve)),"literal_always_upload_artifact");
 const baseline="      - name: Obtain the exact baseline required by original-history tests\n";
 const run="      - name: Run exact repository tests with complete preservation accounting\n";
 need(wf.slice(wf.indexOf(baseline),wf.indexOf(run))===oldWf.slice(oldWf.indexOf(baseline),oldWf.indexOf(run)),"literal_baseline_fetch_and_tree");
 need(wf.slice(0,wf.indexOf("jobs:\n"))===oldWf.slice(0,oldWf.indexOf("jobs:\n")),"literal_narrow_trigger_permissions_and_bytecode");
 for(const fragment of ["timeout-minutes: 70","timeout-minutes: 55","persist-credentials: false","if: failure()","MAX_STREAM = 67108864","MAX_PRINT = 4194304","DIAGNOSTIC_STREAM_IDENTITY","include-hidden-files: true","overwrite: false","timeout --signal=TERM --kill-after=5s 90s"])need(wf.includes(fragment),"preserved_or_bounded_workflow_guard:"+fragment);
 need(wf.includes('phase_names = ("005-maintained-writer-compact24", "006-repository-unittest-discovery")')&&wf.includes("DIAGNOSTIC_PHASE_UNIQUE")&&wf.includes("DIAGNOSTIC_COMPLETE_CONFIG"),"both_exact_failure_phases");
 const blocks=[];const lines=wf.split("\n");
 for(let i=0;i<lines.length;i++)if(lines[i]==="        run: |"){
  const block=[];while(i+1<lines.length&&(lines[i+1].startsWith("          ")||lines[i+1]===""))block.push(lines[++i].slice(10));
  blocks.push(block.join("\n")+"\n");
 }
 need(blocks.length===4,"exact_four_bounded_run_steps");
 const blockBytes=blocks.map(b=>H.utf8(b).length);
 for(const [i,n]of blockBytes.entries())need(n<=21000,"run_block_limit:"+i,n);
 const driver=raw["literal/public_maintenance.py"];
 for(const fragment of ["MAX_BLOB = 100663296","MAX_EVIDENCE = 2147483648","\"cpu_seconds\":1200","\"wall_seconds\":1800","\"address_space_bytes\":8589934592","\"stack_bytes\":67108864","\"affinity_count\":1","\"stream_bytes_combined\":67108864","\"cleanup_seconds\":5","\"max_descendants\":128","\"max_tracked_processes\":1024","\"max_proc_entries\":65536","OWNED_PROCESS_CLEANUP","EXACT_PUBLIC_COMMIT","EXACT_PUBLIC_TREE","CLEAN_CHECKOUT","DISJOINT_GENERATED_DOMAINS"])need(driver.includes(fragment),"literal_driver_guard:"+fragment);
 function receiptModel(r){
  return r.status==="PASS"&&Number.isInteger(r.testsRun)&&r.testsRun===24&&equal(r.expected_ids,ids)&&equal(r.started_ids,ids)&&equal(r.passed_ids,ids)&&["errors","failures","skipped","expected_failures","unexpected_successes"].every(k=>Number.isInteger(r[k])&&r[k]===0)&&equal(r.inputs_before,fixturePins)&&equal(r.inputs_after,fixturePins);
 }
 const good={status:"PASS",testsRun:24,expected_ids:ids,started_ids:ids,passed_ids:ids,errors:0,failures:0,skipped:0,expected_failures:0,unexpected_successes:0,inputs_before:fixturePins,inputs_after:fixturePins};
 function model(name,mutator,expect){const r=JSON.parse(JSON.stringify(good));mutator(r);const got=receiptModel(r);need(got===expect,"qualified_JS_receipt_model:"+name);models.push({name,accepted:got,qualification:"JavaScript structural receipt model only; no Python execution."});}
 model("complete exact receipt",()=>{},true);
 model("boolean case count",r=>{r.testsRun=true;},false);
 model("missing executed case",r=>{r.started_ids.pop();},false);
 model("extra successful case",r=>{r.passed_ids.push("extra");},false);
 model("reordered executed names",r=>{[r.started_ids[0],r.started_ids[1]]=[r.started_ids[1],r.started_ids[0]];},false);
 model("skipped case",r=>{r.skipped=1;},false);
 model("expected failure",r=>{r.expected_failures=1;},false);
 model("unexpected success",r=>{r.unexpected_successes=1;},false);
 model("test error",r=>{r.errors=1;},false);
 model("boolean zero failures",r=>{r.failures=false;},false);
 model("changed input bytes",r=>{r.inputs_after["tools/maintenance_preservation_map.py"].bytes++;},false);
 model("omitted input",r=>{delete r.inputs_after["tools/registry_fragments.py"];},false);
 model("failed suite",r=>{r.status="FAILED";},false);
 need(checks.every(c=>c.pass),"all_conditions_pass");
 return {schema:"p196.maintained-map-writer.actual24-ci.SOURCE-CHECK.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),conditions:checks.length,qualified_JS_models:models.length,selected_public_target:target,source_pin_provider_joins:104,owned_inputs:14,owned_methods:24,selected_commands:2,successful_driver_phases:11,whole_pairs:2,whole_spans:spanCount,run_block_bytes:blockBytes,checks,models,actual_Python:null,CI_candidate:null,execution_authority:null,native_acceptance:null,production_DATA:null,qualification:"Complete current CI source/byte inverses and direct commit/root/tools provider joins only. Existing exact fixture/repair review is reused, not rerun. Root must independently review, materialize and activate the two-file CI change; actual owned24 and unfiltered discovery remain pending."};
};