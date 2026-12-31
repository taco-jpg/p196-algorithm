return function verifyFixed51CI(H,T,sourceRaw,externalRaw) {
 "use strict";
 const S=JSON.parse(sourceRaw),checks=[],models=[];
 function need(ok,name,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("CI106_SOURCE_REFUSAL:"+name);}
 function typed(v){if(v===null)return"null";if(Array.isArray(v))return"["+v.map(typed).join(",")+"]";if(typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+typed(v[k])).join(",")+"}";return typeof v+":"+JSON.stringify(v);}
 const equal=(a,b)=>typed(a)===typed(b);
 function validPin(p){return p&&Number.isInteger(p.bytes)&&p.bytes>=0&&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256);}
 const roles=["before/config.json","after/config.json","before/workflow.yml","after/workflow.yml","owned106-runner.py","success-template.py","success-receipt.py","transformer.js","literal/public_maintenance.py","literal/process_runtime.py","literal/test-map.json","literal/fixed51-fixtures.json","literal/old66-tests.py","literal/new40-tests.py","literal/assemble-interval.py","literal/verify66.py","literal/interval-delivery.json","whole-pairs.json","target/commit.json","target/root.json","target/tools.json","target/tests.json","current-ci/commit.json","current-ci/ref.json","current-ci/recursive.json","observer-correction.json","ci-proposal.json","native-tree-hash.js","source-check.js"];
 need(S.schema==="p196.fixed51-106.public-unit-ci.SOURCE.v1"&&S.status==="SOURCE_ONLY_ACTUAL_PYTHON_PENDING","source_scope");
 need(equal(S.records.map(r=>r.role),roles),"complete_role_domain");
 const raw={},pins={};
 for(const r of S.records){
   const text=Object.hasOwn(r,"complete_utf8")?r.complete_utf8:externalRaw[r.role];
   need(typeof text==="string","whole_record:"+r.role);
   need(validPin(r.identity)&&equal(H.pin(text),r.identity),"complete_identity:"+r.role);
   raw[r.role]=text;pins[r.role]=r.identity;
 }
 need(equal(Object.keys(externalRaw),["literal/fixed51-fixtures.json"]),"one_external_fixture_body");
 for(const [role,blob] of Object.entries({
  "before/config.json":"4e2d0852bad4969dbeef432c7c9371194abb1517",
  "before/workflow.yml":"bf368b5c969581542a36f695a33d7205e8390110",
  "owned106-runner.py":"9874ab03717944b1ecc6a69160097a833a9069a4",
  "transformer.js":"57a14326436173f979a164061f9d78422a55a658",
  "literal/public_maintenance.py":"23c99d53bdc4fbd90c038a2b0ab6bfd387933e91",
  "literal/process_runtime.py":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6",
  "literal/test-map.json":"8bc96a52fc26c023532dd5f2c5deefd533dc62eb",
  "literal/fixed51-fixtures.json":"3cf586164aa69457529ad17bf4a55a1b698b0c27",
  "literal/old66-tests.py":"9b29f60ba17990470adf30ffd5e0cd48407bc9ee",
  "literal/new40-tests.py":"1d07c83520bd3c67f4d068bc06ec19fec222d05e",
  "literal/assemble-interval.py":"e2a37072b4ff494d891a6f0728d93ea93f6fb9d0",
  "literal/verify66.py":"b74bb3da04a0fa061de9dd9034f10f40f26ee423",
  "literal/interval-delivery.json":"050ecbc82611f8795d61f1d544b261d21d43d4c5",
  "native-tree-hash.js":"7c61b0606afb01b39dfe75af47094ae04ac83449"
 }))need(pins[role].git_blob===blob,"selected_literal:"+role);
 need(S.execution_authority===null&&S.actual_Python===null&&S.CI_actual_candidate===null&&
      S.native_acceptance===null&&S.production_DATA===null,"no_fabricated_runtime_or_authority");
 need(S.original_endpoint_requests===0&&S.ref_writes===0,"no_original_or_ref_action");
 const target={commit:"9d2ea7767e50b3f4494d81e620ed6aeb817bf767",tree:"b10ffcbab8ee555e9290c5d72f2ccc442722d888"};
 need(equal(S.selected_public_target,target),"exact_selected_target");
 const built=new Function(raw["transformer.js"])()(H,{
  before_config:raw["before/config.json"],before_workflow:raw["before/workflow.yml"],
  runner:raw["owned106-runner.py"],test_map:raw["literal/test-map.json"],
  success_template:raw["success-template.py"]
 },target);
 need(built.config===raw["after/config.json"]&&built.workflow===raw["after/workflow.yml"]&&
      built.success_receipt===raw["success-receipt.py"],"complete_deterministic_transformer_replay");
 const pairs=JSON.parse(raw["whole-pairs.json"]);
 need(pairs.complete_forward_inverse===true&&equal(pairs.pairs,built.pairs),"exact_two_pair_correspondence");
 let spanCount=0;
 for(const pair of pairs.pairs){
  const before=raw[pair.before_role],after=raw[pair.after_role];
  need(equal(H.pin(before),pair.before)&&equal(H.pin(after),pair.after),"whole_pair_identities:"+pair.before_role);
  let forward="",inverse="",a=0,b=0;
  for(const span of pair.spans){
   spanCount++;
   need(Number.isInteger(span.before_start)&&span.before_start>=a&&Number.isInteger(span.after_start)&&span.after_start>=b,"ordered_nonoverlapping_span:"+span.name);
   need(before.slice(span.before_start,span.before_end)===span.before&&after.slice(span.after_start,span.after_end)===span.after,"literal_changed_span:"+span.name);
   need(H.utf8(before.slice(0,span.before_start)).length===span.before_start_utf8&&H.utf8(before.slice(0,span.before_end)).length===span.before_end_utf8&&H.utf8(after.slice(0,span.after_start)).length===span.after_start_utf8&&H.utf8(after.slice(0,span.after_end)).length===span.after_end_utf8,"byte_offsets:"+span.name);
   need(before.slice(a,span.before_start)===after.slice(b,span.after_start),"literal_untouched_span:"+span.name);
   forward+=before.slice(a,span.before_start)+span.after;inverse+=after.slice(b,span.after_start)+span.before;
   a=span.before_end;b=span.after_end;
  }
  forward+=before.slice(a);inverse+=after.slice(b);
  need(forward===after&&inverse===before,"whole_forward_inverse:"+pair.before_role);
 }
 need(spanCount===8,"exact_eight_changed_regions");
 const before=JSON.parse(raw["before/config.json"]),after=JSON.parse(raw["after/config.json"]);
 need(Object.keys(before.source_pins).length===104&&Object.keys(after.source_pins).length===112,"104_to_112_pins");
 for(const [path,p] of Object.entries(before.source_pins))need(equal(after.source_pins[path],p),"all104_literal_source_pins:"+path);
 need(equal(Object.keys(before),Object.keys(after)),"literal_config_field_domain");
 for(const k of Object.keys(before).filter(k=>!["target","source_pins","commands"].includes(k)))need(equal(before[k],after[k]),"literal_config_field:"+k);
 need(after.mode==="inspect"&&after.remote_writes===false&&after.reviewed_manifest_transformation===false&&equal(after.declared_obsolete_generated_paths,[]),"read_only_preservation_mode");
 need(after.commands.length===2&&after.commands[0].stage==="fixed51-historical106"&&after.commands[0].critical===true,"exact_dedicated106_command");
 need(equal(after.commands[0].argv,["python3","-I","-B","-c",raw["owned106-runner.py"],"<external-evidence>","<public-controls>"]),"whole_runner_invocation");
 need(equal(after.commands[1],before.commands[1])&&equal(after.commands[1].argv,["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py","-v"])&&after.commands[1].critical===true,"literal_complete_unfiltered_discovery");
 need(!after.commands.some(c=>c.stage.includes("compact24")),"no_gratuitous24_dedicated_gate");

 const map=JSON.parse(raw["literal/test-map.json"]),runner=raw["owned106-runner.py"],receipt=raw["success-receipt.py"];
 function assignment(name){const line=runner.split("\n").find(l=>l.startsWith(name+" = "));need(!!line,"runner_literal_assignment:"+name);return JSON.parse(line.slice(name.length+3));}
 const ids=assignment("EXPECTED_IDS"),groups=assignment("GROUPS"),locations=assignment("CI_PATHS");
 const methods=(text)=>[...text.matchAll(/^    def (test\w+)\(/gm)].map(m=>m[1]).sort();
 const oldMethods=methods(raw["literal/old66-tests.py"]),newMethods=methods(raw["literal/new40-tests.py"]);
 need(oldMethods.length===66&&newMethods.length===40,"all66_plus40_source_methods");
 const expected=oldMethods.map(n=>"test_audit_fixed_interval_manifests.FixedIntervalManifestTests."+n)
  .concat(newMethods.map(n=>"test_audit_fixed51_manifests.Fixed51ManifestTests."+n));
 need(equal(ids,expected)&&new Set(ids).size===106,"exact106_names_and_order");
 need(groups.length===2&&groups[0].count===66&&groups[1].count===40,"exact_case_group_counts");
 need(ids.at(-2).endsWith(".test39_complete_dispatcher_parse_and_exact_failure_inverse")&&ids.at(-1).endsWith(".test40_complete_dispatcher_import_with_literal_r627_dependency"),"whole_dispatcher_cases_selected");
 for(const fragment of ["ast.parse(original.decode","ast.parse(raw.decode","compile(parsed","spec.loader.exec_module(module)","self.assertEqual(module.ROOT, ROOT)","mock.patch(\"subprocess.run\"","DISPATCHER_AFTER","R627_PIN"])need(raw["literal/new40-tests.py"].includes(fragment),"whole_dispatcher_case_mechanism:"+fragment);
 need(map.files.length===27&&map.file_count===27&&map.total_bytes===9065259&&map.required_total_cases===106,"exact27_file_fixture_map");
 const mapPins=Object.fromEntries(map.files.map(f=>[f.path,f.identity]));
 need(Object.keys(mapPins).length===27&&Object.values(mapPins).reduce((a,p)=>a+p.bytes,0)===9065259,"complete_fixture_bytes_and_unique_paths");
 for(const row of map.files)need(validPin(row.identity)&&row.mode==="100644"&&row.type==="blob","typed_fixture_tuple:"+row.path);
 need(Object.keys(locations).length===18,"exact18_external_fixture_locations");
 need(equal(mapPins["fixtures/fixed51-manifests.json"],pins["literal/fixed51-fixtures.json"]),"new_fixture_pack_complete_identity");
 const pack=JSON.parse(raw["literal/fixed51-fixtures.json"]);
 need(pack.schema==="p196.fixed51-manifest-fixtures.v1"&&pack.records.length===4,"four_new_complete_original_fixture_bodies");
 for(const row of pack.records)need(equal(H.pin(row.complete_utf8),row.identity),"whole_original_fixture_body:"+row.identity.git_blob);
 const delivery=JSON.parse(raw["literal/interval-delivery.json"]);
 need(delivery.parts.length===14&&delivery.whole_hosted===false&&delivery.complete_partition_inverse===true,"literal14_part_delivery");
 for(const p of delivery.parts){
  const role="fixtures/"+p.role;
  need(equal(mapPins[role],p.identity),"old_fixture_part_join:"+role);
 }
 for(const [role,path]of [["literal/assemble-interval.py","fixtures/assemble-interval.py"],["literal/verify66.py","fixtures/verify66.py"],["literal/interval-delivery.json","fixtures/interval-delivery.json"]])need(equal(pins[role],mapPins[path]),"literal_fixture_control_join:"+role);
 for(const fragment of [
  "os.O_RDONLY | os.O_NOFOLLOW","STABLE_COMPLETE_SELECTED_INPUT","EXACT_SELECTED_INPUT_IDENTITY:",
  "ALL_27_INPUTS_PRESENT","before = inputs()","after = inputs()","OLD_FIXTURE_PIN",
  'invoke_main(assembler, ["--index"','invoke_main(verifier, ["--result"',
  "module.FIXTURES = str(","EXACT_CASE_GROUP_DOMAIN","result.started_ids == expected",
  "result.passed_ids == expected","len(result.expectedFailures)","len(result.unexpectedSuccesses)",
  "and not any(group_counts.values())","total_run == 106","started_ids == EXPECTED_IDS",
  "passed_ids == EXPECTED_IDS","before == after == expected_inputs",
  'write_report(output / "fixed51-106.json", receipt)','"P196_FIXED51_106_RESULT "',
  "MAX_REPORT = 4194304","MAX_INPUT = 1048576","stream.flush()","os.fsync(stream.fileno())"
 ])need(runner.includes(fragment),"owned_case_guard:"+fragment);
 need(!runner.includes("subprocess.")&&!runner.includes("urlopen")&&!runner.includes("requests."),"runner_has_no_network_or_child_execution");
 for(const fragment of [
  "EXACT_106_AND_UNFILTERED_COMMANDS","EXACT_106_CASE_DOMAIN","EXACT_DERIVED_PHASE_DOMAIN",
  "EXACT_ACTUAL_106_COUNT","EXACT_106_IDENTITIES_","ZERO_CASE_EXCEPTION_",
  "ALL_27_INPUTS_UNCHANGED","WHOLE_DISPATCHER_PARSE_AND_IMPORT_CASES","WHOLE_GROUP_REPORT",
  "ZERO_GROUP_CASE_EXCEPTION_","OWNED_STREAM_WHOLE_IDENTITY","ACTUAL_106_MARKER_REPORT_JOIN",
  "UNCHANGED_PUBLIC_TREE_AND_NO_NATIVE_CREDIT","COMPLETE_STREAMS_AND_CLEANUP",
  'len(encoded) <= 65536','type(report.get("testsRun")) is int',
  'type(report.get("complete_input_count")) is int'
 ])need(receipt.includes(fragment),"success_receipt_guard:"+fragment);
 need(receipt.includes(JSON.stringify(pins["after/config.json"]))&&receipt.includes(JSON.stringify(target)),"bound_receipt_config_target");
 const wf=raw["after/workflow.yml"];
 need(wf.includes(receipt.trimEnd().split("\n").map(l=>"          "+l).join("\n")),"literal_whole_receipt_in_workflow");
 for(const fragment of [
  "branches: [organization/synthetic-migration-fixtures-01]","'.github/public-p196-unittests/**'",
  "'.github/workflows/verify-public-p196-unittests.yml'","contents: read","persist-credentials: false",
  "PYTHONDONTWRITEBYTECODE: '1'","timeout-minutes: 70","timeout-minutes: 55",
  "517b895d18591aaa1fb7730d1e016de89cc23153","b193c5ab4e7b8ac1a74d177cb43a082746c9b80c",
  "/.github/public-p196-fixed-interval/","if: success()","if: failure()","if: always()",
  "DIAGNOSTIC_STREAM_IDENTITY","MAX_STREAM = 67108864","MAX_PRINT = 4194304",
  "include-hidden-files: true","overwrite: false","retention-days: 30","compression-level: 6",
  "timeout --signal=TERM --kill-after=5s 90s"
 ])need(wf.includes(fragment),"preserved_workflow_guard:"+fragment);
 need(wf.includes('phase_names = ("005-fixed51-historical106", "006-repository-unittest-discovery")'),"both_complete_failure_stream_domains");
 need(wf.includes(pins["after/config.json"].sha256)&&wf.includes(target.commit),"operative_workflow_pins");
 const driver=raw["literal/public_maintenance.py"];
 for(const fragment of ["MAX_BLOB = 100663296","MAX_EVIDENCE = 2147483648",'"cpu_seconds":1200','"wall_seconds":1800','"address_space_bytes":8589934592','"stack_bytes":67108864','"affinity_count":1','"stream_bytes_combined":67108864','"cleanup_seconds":5','"max_descendants":128','"max_tracked_processes":1024','"max_proc_entries":65536',"OWNED_PROCESS_CLEANUP","EXACT_PUBLIC_COMMIT","EXACT_PUBLIC_TREE","CLEAN_CHECKOUT","after-private-index","after-exact-diff","after-tree-inventory"])need(driver.includes(fragment),"literal_driver_resource_and_preservation_guard:"+fragment);
 need(equal(built.run_block_bytes,[287,1378,11139,6233])&&built.run_block_bytes.every(n=>n<=21000),"four_complete_bounded_run_blocks",built.run_block_bytes);

 const commit=JSON.parse(raw["target/commit.json"]),root=JSON.parse(raw["target/root.json"]),tools=JSON.parse(raw["target/tools.json"]),tests=JSON.parse(raw["target/tests.json"]);
 need(commit.sha===target.commit&&commit.tree.sha===target.tree&&commit.parents.length===1&&commit.parents[0].sha==="5391bf66a4b47e2cb60a792af7819795b52bbbba","fresh_target_commit_tree_sole_parent");
 for(const [name,p]of [["root",root],["tools",tools],["tests",tests]])need(!p.truncated&&T(H,p.tree).sha===p.sha,"fresh_complete_native_provider:"+name);
 need(root.sha===target.tree&&root.tree.find(e=>e.path==="tools").sha===tools.sha&&tools.sha==="fc737749dabe657087911cdeeb0e6b2643656bc0","target_tools_native_join");
 need(tools.tree.find(e=>e.path==="tests").sha===tests.sha&&tests.sha==="d59757caf7dbc15a1e8e0d64656d062f43a9dfd6","target_tests_native_join");
 need(root.tree.find(e=>e.path==="lean").sha==="029e3ef7c974ed364520afa92b00bc7d40877398","unchanged_active_lean_no_acceptance_transfer");
 for(const [path,p]of Object.entries(after.source_pins)){
  const rest=path.slice(6),entries=rest.startsWith("tests/")?tests.tree:tools.tree;
  const name=rest.startsWith("tests/")?rest.slice(6):rest,entry=entries.find(e=>e.path===name);
  need(path.startsWith("tools/")&&entry?.type==="blob"&&["100644","100755"].includes(entry.mode)&&entry.sha===p.git_blob&&entry.size===p.bytes,"fresh_source_pin_provider:"+path);
 }
 for(const f of map.files.filter(r=>r.path.startsWith("tools/"))){
  const rest=f.path.slice(6),entries=rest.startsWith("tests/")?tests.tree:tools.tree,name=rest.startsWith("tests/")?rest.slice(6):rest;
  const e=entries.find(x=>x.path===name);
  need(equal(after.source_pins[f.path],f.identity)&&e.mode===f.mode&&e.type===f.type,"exact_owned_tools_tuple:"+f.path);
 }
 const correction=JSON.parse(raw["observer-correction.json"]);
 need(correction.status==="AUTHOR_OBSERVER_CORRECTED_NO_SOURCE_CHANGE"&&correction.mismatches.length===1&&correction.prior_tuple.mode==="100755"&&correction.prior_tuple.sha==="cb36532c64feaeb41a7219cfd624fd7c5a18740a","retained_author_observer_error");
 const ciCommit=JSON.parse(raw["current-ci/commit.json"]),ref=JSON.parse(raw["current-ci/ref.json"]),ci=JSON.parse(raw["current-ci/recursive.json"]);
 const expectedParent="3d255f82955180326c7e841e6c73c15055c1440b",expectedTree="08c4f90773d6f02e53cbac980224e379eccbf8ed";
 need(ciCommit.sha===expectedParent&&ciCommit.tree.sha===expectedTree&&ref.object.sha===expectedParent&&ci.sha===expectedTree&&ci.truncated===false,"fresh_current_CI_commit_ref_root");
 need(equal(S.expected_CI_parent,{commit:expectedParent,tree:expectedTree,files:558}),"exact_expected_CI_parent");
 const leaves=ci.tree.filter(e=>e.type==="blob").map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,size:e.size}));
 need(leaves.length===558&&new Set(ci.tree.map(e=>e.path)).size===ci.tree.length,"complete_current_CI_domain");
 function forest(files){
  const groups=new Map([["",[]]]);
  for(const e of files){
   const parts=e.path.split("/"),name=parts.pop(),dir=parts.join("/");
   need(e.path&&!e.path.startsWith("/")&&e.path.split("/").every(p=>p&&p!=="."&&p!==".."),"safe_CI_leaf:"+e.path);
   if(!groups.has(dir))groups.set(dir,[]);groups.get(dir).push({path:name,mode:e.mode,type:e.type,sha:e.sha});
   for(let i=1;i<parts.length;i++){const p=parts.slice(0,i).join("/");if(!groups.has(p))groups.set(p,[]);}
  }
  const out={};
  for(const path of [...groups.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){
   const entries=groups.get(path),sha=T(H,entries).sha;out[path]={sha,entries:entries.slice()};
   if(path){const parts=path.split("/"),name=parts.pop(),parent=parts.join("/");need(groups.has(parent),"complete_native_parent:"+path);groups.get(parent).push({path:name,mode:"040000",type:"tree",sha});}
  }
  return out;
 }
 const beforeForest=forest(leaves);
 need(beforeForest[""].sha===expectedTree&&Object.keys(beforeForest).length===67,"complete_558_leaf_67_directory_CI_root");
 for(const e of ci.tree.filter(e=>e.type==="tree"))need(beforeForest[e.path]?.sha===e.sha,"every_original_CI_directory:"+e.path);
 for(const f of map.files.filter(r=>r.path.startsWith("fixtures/")&&r.path!=="fixtures/fixed51-manifests.json")){
  const path=".github/"+locations[f.path],e=leaves.find(x=>x.path===path);
  need(e?.sha===f.identity.git_blob&&e.size===f.identity.bytes&&e.mode===f.mode&&e.type===f.type,"reused_complete_fixture_tuple:"+f.path);
 }
 const proposal=JSON.parse(raw["ci-proposal.json"]);
 need(proposal.status==="COMPUTED_ONLY_NOT_CREATED"&&proposal.actual_commit===null&&proposal.execution_authority===null,"inert_tree_proposal");
 need(proposal.expected_parent===expectedParent&&proposal.before_tree===expectedTree&&proposal.before_files===558&&proposal.after_files===560&&equal(proposal.delta,{A:2,M:2,D:0}),"exact_2A2M_proposal_domain");
 const expectedOperations=[
  {path:".github/public-p196-unittests/config.json",kind:"M",identity:pins["after/config.json"]},
  {path:".github/workflows/verify-public-p196-unittests.yml",kind:"M",identity:pins["after/workflow.yml"]},
  {path:".github/public-p196-unittests/fixed51-test-map.json",kind:"A",identity:pins["literal/test-map.json"]},
  {path:".github/public-p196-unittests/fixed51-manifests.json",kind:"A",identity:pins["literal/fixed51-fixtures.json"]}
 ];
 need(equal(proposal.operations.map(o=>({path:o.path,kind:o.kind,identity:o.identity})),expectedOperations),"exact_four_proposed_paths_and_bytes");
 const afterLeaves=new Map(leaves.map(e=>[e.path,e]));
 for(const op of proposal.operations){
  const old=afterLeaves.get(op.path);
  need((op.kind==="A")===!old,"exact_A_M_existence:"+op.path);
  need(equal(op.before,old?{mode:old.mode,type:old.type,git_blob:old.sha,bytes:old.size}:null)&&equal(op.after,{mode:"100644",type:"blob",git_blob:op.identity.git_blob,bytes:op.identity.bytes}),"exact_operation_before_after:"+op.path);
  afterLeaves.set(op.path,{path:op.path,mode:"100644",type:"blob",sha:op.identity.git_blob,size:op.identity.bytes});
 }
 need(leaves.find(e=>e.path===expectedOperations[0].path).sha===pins["before/config.json"].git_blob&&leaves.find(e=>e.path===expectedOperations[1].path).sha===pins["before/workflow.yml"].git_blob,"actual_CI_preimages");
 const afterForest=forest([...afterLeaves.values()]);
 need(afterLeaves.size===560&&afterForest[""].sha===proposal.expected_after_tree&&proposal.expected_after_tree==="2218870f1e227a62d1c772acd789d4eba8bc0abc","computed_exact_successor_tree");
 const changed=Object.keys(afterForest).filter(p=>beforeForest[p]?.sha!==afterForest[p].sha).map(path=>({path,before:beforeForest[path]?.sha||null,after:afterForest[path].sha,entries:afterForest[path].entries}));
 need(equal(changed,proposal.changed_directories)&&changed.length===4,"complete_four_directory_forward_recipes");
 const inverse=new Map(afterLeaves);
 for(const op of proposal.operations){if(op.before)inverse.set(op.path,{path:op.path,mode:op.before.mode,type:op.before.type,sha:op.before.git_blob,size:op.before.bytes});else inverse.delete(op.path);}
 need(forest([...inverse.values()])[""].sha===expectedTree,"complete_proposed_CI_tree_inverse");
 need(proposal.literal_existing_leaves===556&&leaves.filter(e=>!proposal.operations.some(o=>o.path===e.path)).every(e=>equal(e,afterLeaves.get(e.path))),"all556_other_existing_leaves_literal");

 const fixturePins=Object.fromEntries(map.files.map(f=>[f.path,f.identity]));
 function receiptModel(r){
  return r.status==="PASS"&&Number.isInteger(r.testsRun)&&r.testsRun===106&&
   equal(r.expected_ids,ids)&&equal(r.started_ids,ids)&&equal(r.passed_ids,ids)&&
   ["errors","failures","skipped","expected_failures","unexpected_successes"].every(k=>Number.isInteger(r[k])&&r[k]===0)&&
   Number.isInteger(r.complete_input_count)&&r.complete_input_count===27&&
   equal(r.inputs_before,fixturePins)&&equal(r.inputs_after,fixturePins)&&
   equal(r.test_map,pins["literal/test-map.json"])&&
   equal(r.dispatcher_parse_and_import_case_ids,ids.slice(-2));
 }
 const good={status:"PASS",testsRun:106,expected_ids:ids,started_ids:ids,passed_ids:ids,
  errors:0,failures:0,skipped:0,expected_failures:0,unexpected_successes:0,complete_input_count:27,
  inputs_before:fixturePins,inputs_after:fixturePins,test_map:pins["literal/test-map.json"],
  dispatcher_parse_and_import_case_ids:ids.slice(-2)};
 function model(name,mutate,expected){
  const r=JSON.parse(JSON.stringify(good));mutate(r);const got=receiptModel(r);
  need(got===expected,"qualified_JS_receipt_model:"+name);
  models.push({name,accepted:got,qualification:"JavaScript structural receipt model only; no Python execution or float-versus-int coercion claim."});
 }
 model("exact106_complete27",()=>{},true);
 model("old66_only",r=>{r.testsRun=66;},false);
 model("new40_only",r=>{r.testsRun=40;},false);
 model("boolean_count",r=>{r.testsRun=true;},false);
 model("missing_started_case",r=>{r.started_ids.pop();},false);
 model("missing_successful_case",r=>{r.passed_ids.pop();},false);
 model("reordered_names",r=>{[r.passed_ids[0],r.passed_ids[1]]=[r.passed_ids[1],r.passed_ids[0]];},false);
 model("extra_case",r=>{r.passed_ids.push("extra");},false);
 model("skip_refused",r=>{r.skipped=1;},false);
 model("expected_failure_refused",r=>{r.expected_failures=1;},false);
 model("unexpected_success_refused",r=>{r.unexpected_successes=1;},false);
 model("error_refused",r=>{r.errors=1;},false);
 model("failure_refused",r=>{r.failures=1;},false);
 model("boolean_zero_refused",r=>{r.errors=false;},false);
 model("omitted_fixture",r=>{delete r.inputs_after["fixtures/fixed51-manifests.json"];},false);
 model("changed_dispatcher",r=>{r.inputs_after["tools/audit_checkpoints.py"].bytes++;},false);
 model("wrong_map",r=>{r.test_map.git_blob="0".repeat(40);},false);
 model("missing_dispatcher_import_case",r=>{r.dispatcher_parse_and_import_case_ids.pop();},false);
 model("false_complete_input_count",r=>{r.complete_input_count=26;},false);
 model("failed_status",r=>{r.status="FAILED";},false);
 const constructor=new Function(raw["transformer.js"])();
 const inputs={before_config:raw["before/config.json"],before_workflow:raw["before/workflow.yml"],
  runner:raw["owned106-runner.py"],test_map:raw["literal/test-map.json"],success_template:raw["success-template.py"]};
 for(const [name,mutation,newTarget]of [
  ["null_target",()=>{},null],
  ["boolean_tree",()=>{},{...target,tree:true}],
  ["short_commit",()=>{},{...target,commit:"short"}],
  ["extra_target_key",()=>{},{...target,authority:true}],
  ["changed_runner",i=>{i.runner+=" ";},target],
  ["changed_map",i=>{i.test_map+=" ";},target],
  ["changed_config",i=>{i.before_config+=" ";},target],
  ["changed_workflow",i=>{i.before_workflow+=" ";},target]
 ]){
  const value={...inputs};mutation(value);let refused=false;
  try{constructor(H,value,newTarget);}catch(e){refused=String(e).includes("CI106_REFUSAL:");}
  need(refused,"actual_JS_constructor_refusal:"+name);
  models.push({name,rejected:refused,qualification:"Actual deterministic JavaScript constructor refusal; no Python/runtime execution."});
 }
 need(checks.every(c=>c.pass),"all_current_conditions_pass");
 return {schema:"p196.fixed51-106.public-unit-ci.SOURCE-CHECK.v1",status:"PASS_SOURCE_ONLY",
  source:H.pin(sourceRaw),conditions:checks.length,qualified_models:models.length,
  complete_records:roles.length,external_fixture_bodies:1,source_pin_provider_joins:112,
  owned_cases:106,old_cases:66,new_cases:40,whole_fixture_files:27,fixture_bytes:9065259,
  source_pairs:2,changed_regions:spanCount,selected_commands:2,successful_driver_phases:11,
  existing_CI_files:558,computed_CI_files:560,computed_CI_tree:proposal.expected_after_tree,
  literal_other_CI_files:556,changed_CI_directories:4,run_block_bytes:built.run_block_bytes,
  checks,models,actual_Python:null,CI_actual_candidate:null,execution_authority:null,
  native_acceptance:null,production_DATA:null,
  qualification:"Complete source/byte inverses, fresh target root/tools/test joins, original 558-file CI native forest and computed four-file successor only. Existing adapter source/fixture reviews are retained, not promoted to actual106 or full discovery. Root must review/materialize/activate. No original Actions endpoint or ref mutation occurred."};
};