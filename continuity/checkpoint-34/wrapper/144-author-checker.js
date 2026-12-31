return function checkContinuation144(H,T,hi,F){
"use strict";
const checks=[],models=[],need=(v,k)=>{if(v!==true)throw Error(k);checks.push(k);};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const M=JSON.parse(F.manifest),SM=JSON.parse(F["source-map"]),A=JSON.parse(F.ACTUAL),P=JSON.parse(F["upstream-SOURCE"]),C=JSON.parse(F.correspondence),W=JSON.parse(F["workflow-pair"]),order=["batch","suffix","normalized","archive"];
need(H.pin(F["upstream-SOURCE"]).git_blob==="b732dbbd34f11af4b2dba09d8c54171a7bb6d5b3","exact-completed-wrapper-SOURCE");
need(same(H.pin(F["upstream-SOURCE"]),M.source)&&same(M.source,SM.source),"upstream-whole-bindings");
need(same(H.pin(F["source-map"]),M.source_map),"whole-source-map");
need(M.schema==="p196.continuation144.synthetic-fixture-selection.v1"&&SM.schema==="p196.continuation144.fixture-maps.v1","exact-packet-schemas");
need(equal(M.stage_order,order)&&equal(SM.stage_order,order)&&equal(SM.profiles.map(x=>x.stage),order),"exact-four-profile-order");
need(equal(SM.counts,{profiles:4,files:91,unique_blobs:40,bytes:4941483,cases_each:36,cases_total:144}),"measured-file-domain");
const maps={},expected=[],unique={};
for(const p of SM.profiles){
 need(same(H.pin(p.complete_utf8),p.identity),"whole-original-map:"+p.stage);
 const old=P.records.find(r=>r.role==="test-only/"+p.stage+"-map.json");
 need(old&&same(old.identity,p.identity)&&old.complete_utf8===p.complete_utf8,"literal-upstream-map:"+p.stage);
 const m=JSON.parse(p.complete_utf8);maps[p.stage]=m;
 need(m.schema==="p196.fixed-ledger-continuation.test-only-map.v1"&&m.stage===p.stage&&m.case_count===36,"exact-map-scope:"+p.stage);
 need(m.production_DATA===null&&m.authority===null&&m.original_requests===0,"no-map-authority:"+p.stage);
 need(equal(m.command,["python3","-I","-B","integration_controller.py","--mode","cases","--suite","wrapper","--out","wrapper-cases.json"])&&m.seconds===300&&m.memory_bytes===8589934592,"literal-map-invocation:"+p.stage);
 for(const[name,pin]of Object.entries(m.files)){
  need(/^[A-Za-z0-9_.-]+$/.test(name)&&name!=="."&&name!=="..","safe-selected-file:"+p.stage+":"+name);
  const raw=F["blob:"+pin.git_blob];need(typeof raw==="string"&&same(H.pin(raw),pin),"whole-fixture:"+p.stage+":"+name);
  expected.push({path:"continuation144/"+p.stage+"/"+name,mode:"100644",identity:pin});
  if(unique[pin.git_blob])need(same(unique[pin.git_blob],pin),"consistent-shared-blob:"+name);else unique[pin.git_blob]=pin;
 }
 const d=F["blob:"+m.files["integration_controller.py"].git_blob],spec=JSON.parse(F["blob:"+m.files["runtime-spec.json"].git_blob]),tests=F["blob:"+m.files["test_integration_controller.py"].git_blob];
 need(d.includes("SPEC_PIN = "+JSON.stringify(m.files["runtime-spec.json"])),"controller-specification-pin:"+p.stage);
 need(spec.stage.name===p.stage&&spec.authority===null,"exact-inert-concrete-profile:"+p.stage);
 need(same(spec.bundle_files["continuation_runtime.py"],m.files["continuation_runtime.py"])&&same(spec.bundle_files["original_recovery_reader.py"],m.files["original_recovery_reader.py"]),"literal-required-imports:"+p.stage);
 need(d.includes(m.files["generation_runner.py"].git_blob),"literal-generation-library-pin:"+p.stage);
 const methods=[...tests.matchAll(/^    def (test\d\d_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 const suite=spec.case_suites.find(x=>x.name==="wrapper");
 need(methods.length===36&&equal(methods,m.required_case_names)&&suite.count===36&&equal(suite.methods,methods),"all36-literal-methods:"+p.stage);
 need(m.files["test_integration_controller.py"].git_blob==="bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863"&&m.files["continuation_runtime.py"].git_blob==="57340dcecdc2a0ac8fc65cb3da56e1c39f319291","unmodified-tests-runtime:"+p.stage);
 need(d.includes('choices=("run", "cases", "inventory", "git-input")')&&d.includes('if args.mode == "cases": return cases(args)'),"selected-case-route:"+p.stage);
 need(d.includes('cpu = 7200 if mode == "run" else 1200')&&d.includes("(resource.RLIMIT_AS, 8589934592)"),"controller-case-host-limits:"+p.stage);
 need(spec.limits.publication_blob_bytes===100663296&&spec.limits.input_total_bytes===805306368,"production-caps-literal:"+p.stage);
}
need(equal(M.files,expected)&&expected.length===91&&Object.keys(unique).length===40,"exact91-instance40-blob-map");
need(expected.reduce((n,r)=>n+r.identity.bytes,0)===4941483&&Object.values(unique).reduce((n,r)=>n+r.bytes,0)===2264918,"complete-actual-byte-accounting");
need(M.file_count===91&&M.unique_blob_count===40&&M.total_fixture_bytes===4941483&&M.source_total_cap===16777216&&M.expected_total===144,"fixed-measured-manifest");
need(M.production_authority===null&&M.production_input_admitted===false&&M.publication_from_job===false&&M.native_acceptance===null,"inert-test-manifest");
const testBytes=F["blob:bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863"];
for(const stage of order){
 const s=M.suites.find(r=>r.stage===stage),m=maps[stage];
 need(s&&s.name==="wrapper-"+stage&&s.kind==="fixed_continuation_wrapper"&&s.class_name==="ContinuationTests"&&s.case_count===36,"exact-suite:"+stage);
 need(s.cwd==="continuation144/"+stage&&s.entry===s.cwd+"/integration_controller.py"&&s.test_file===s.cwd+"/test_integration_controller.py","isolated-source-directory:"+stage);
 need(s.report==="wrapper-"+stage+"-cases.json"&&s.report_schema==="p196.ledger-append.runtime.v1.owned-cases","distinct-receipt:"+stage);
 need(equal(s.python_flags,["-I","-B"])&&equal(s.cli_fixed_arguments,["--mode","cases","--suite","wrapper"])&&s.output_argument==="--out","only-case-CLI:"+stage);
 need(s.wall_seconds===300&&s.cpu_seconds===1200&&s.address_space_bytes===8589934592,"compatible-bounded-child-limits:"+stage);
 need(equal(s.expected_methods,m.required_case_names),"exact-fixture-name-domain:"+stage);
}
need(M.suites.length===4&&M.whole_wall_seconds===1440,"finite-four-suite-domain");
need(same(H.pin(C.before.complete_utf8),C.before.identity)&&same(H.pin(C.after.complete_utf8),C.after.identity)&&C.after.complete_utf8===F.runner,"whole-runner-pair");
need(C.before.identity.git_blob==="87035644649c731351688d5403b1ee85770b4a90"&&C.ordered_edits.length===12,"exact-reviewed-beforeimage-and-edit-domain");
let forward=C.before.complete_utf8;
for(const e of C.ordered_edits){
 need(same(H.pin(forward),e.source_before),"pair-stage-before:"+e.label);
 const at=forward.indexOf(e.before);need(at>=0&&forward.indexOf(e.before,at+e.before.length)<0&&H.utf8(forward.slice(0,at)).length===e.UTF8_offset,"unique-forward-span:"+e.label);
 forward=forward.slice(0,at)+e.after+forward.slice(at+e.before.length);
 need(same(H.pin(forward),e.source_after),"pair-stage-after:"+e.label);
}
need(forward===F.runner,"complete-forward-runner");
for(const e of C.ordered_edits.slice().reverse()){
 const at=forward.indexOf(e.after);need(at>=0&&forward.indexOf(e.after,at+e.after.length)<0,"unique-inverse-span:"+e.label);
 forward=forward.slice(0,at)+e.before+forward.slice(at+e.after.length);
 need(same(H.pin(forward),e.source_before),"complete-inverse-stage:"+e.label);
}
need(forward===C.before.complete_utf8&&C.fixture_body_changes===0&&C.production_body_changes===0,"whole-prior-runner-inverse");
need(same(H.pin(W.before.complete_utf8),W.before.identity)&&same(H.pin(W.after.complete_utf8),W.after.identity)&&W.after.complete_utf8===F.workflow,"whole-workflow-pair");
need(W.before.identity.git_blob==="d79f39c2f3db16f718190b8a55a3926002ccf837","completed-custody-workflow-beforeimage");
for(const t of["contents: read","persist-credentials: false","if: always()","compression-level: 6","overwrite: false","timeout-minutes: 35","timeout-minutes: 26","run_continuation144_fixtures.py"]){
 need(F.workflow.includes(t),"actual-fixture-workflow:"+t);
}
need(!/recover_current95|GH_TOKEN|contents: write|actions: read|--mode run|original\.zip/.test(F.workflow),"no-acquisition-or-production-workflow");
for(const [name,raw]of[["run_continuation144_fixtures.py",F.runner],["continuation144_manifest.json",F.manifest],["continuation144_source_maps.json",F["source-map"]]])need(F.workflow.includes(JSON.stringify(name)+": "+JSON.stringify(H.pin(raw).sha256)),"whole-workflow-control:"+name);
for(const t of["SOURCE_PIN = "+JSON.stringify(H.pin(F["upstream-SOURCE"])),"SOURCE_MAP_PIN = "+JSON.stringify(H.pin(F["source-map"])),"state.st_nlink != 1","source map changed","os.pidfd_open(pid)","signal.pidfd_send_signal","record[\"controls_after\"]"]){
 need(F.runner.includes(t),"retained-runner-boundary:"+t);
}
need(F.runner.includes("300,1200,8589934592")&&F.runner.includes("STARTED > 1440")&&F.runner.includes('record["expected_cases"] == 144'),"exact-owned-resource-dispatch");
need(!F.runner.includes("urllib")&&!F.runner.includes("/actions/")&&!F.runner.includes("git push")&&!F.runner.includes("--mode run"),"runner-no-original-or-production-route");
const B=JSON.parse(A.complete_before_map.complete_utf8),D=JSON.parse(A.complete_after_map.complete_utf8),bt=hi(H,T,B),dt=hi(H,T,D);
need(same(H.pin(A.complete_before_map.complete_utf8),A.complete_before_map.identity)&&same(H.pin(A.complete_after_map.complete_utf8),A.complete_after_map.identity),"whole-file-maps");
need(bt.root==="25d65c8c872419f094e711802feb8bfcec47ed9f"&&dt.root===A.candidate.tree,"complete-tree-forward");
need(Object.keys(B).length===295&&Object.keys(D).length===389&&Object.keys(dt.directories).length===42,"complete-tree-counts");
const providers=Object.fromEntries(A.providers.map(r=>{need(same(H.pin(r.complete_utf8),r.identity),"whole-actual-provider:"+r.role);return[r.role,JSON.parse(r.complete_utf8)];}));
for(const[side,tree,map]of[["base",bt,B],["target",dt,D]]){
 const q=providers[side+"-recursive"];need(q.truncated===false&&q.sha===tree.root,"complete-recursive-provider:"+side);
 const files=q.tree.filter(e=>e.type==="blob"),dirs=q.tree.filter(e=>e.type==="tree");
 need(files.length===Object.keys(map).length,"complete-provider-file-count:"+side);
 for(const e of files)need(map[e.path]&&["mode","type","sha","size"].every(k=>map[e.path][k]===e[k]),"actual-complete-leaf:"+side+":"+e.path);
 for(const e of dirs)need(tree.directories[e.path]?.sha===e.sha,"actual-all-directory-hash:"+side+":"+e.path);
}
need(providers["candidate-commit"].sha===A.candidate.commit&&providers["candidate-commit"].tree.sha===dt.root&&providers["candidate-commit"].parents.length===1&&providers["candidate-commit"].parents[0].sha===A.candidate.parent,"exact-candidate-sole-parent");
need(A.candidate.parent==="94aa5e1617de6a36621e4de58f81691cb1c7afd8"&&providers["base-commit"].sha===A.candidate.parent&&providers["base-commit"].tree.sha===bt.root,"exact-completed-acquisition-parent");
for(const role of["construction-ref","unchanged-ref"])need(providers[role].ref==="refs/heads/organization/synthetic-migration-fixtures-01"&&providers[role].object.sha===A.candidate.parent,"fresh-detached-ref:"+role);
const expectedOps=expected.map(r=>({path:r.path,mode:"100644",type:"blob",sha:r.identity.git_blob,size:r.identity.bytes}));
for(const [path,raw]of[["run_continuation144_fixtures.py",F.runner],["continuation144_manifest.json",F.manifest],["continuation144_source_maps.json",F["source-map"]],[".github/workflows/synthetic-migration-fixtures.yml",F.workflow]]){const p=H.pin(raw);expectedOps.push({path,mode:"100644",type:"blob",sha:p.git_blob,size:p.bytes});}
need(equal(A.operations,expectedOps)&&A.operations.length===95,"all-exact95-operations");
let literal=0,added=0,modified=0;const inverse={...D};
for(const[path,b]of Object.entries(B)){need(D[path]!==undefined,"no-deletion:"+path);if(equal(b,D[path]))literal++;else {modified++;need(path===".github/workflows/synthetic-migration-fixtures.yml"&&b.sha===W.before.identity.git_blob&&D[path].sha===H.pin(F.workflow).git_blob,"sole-workflow-modification");}}
for(const[path,row]of Object.entries(D))if(!B[path]){added++;delete inverse[path];}
inverse[".github/workflows/synthetic-migration-fixtures.yml"]=B[".github/workflows/synthetic-migration-fixtures.yml"];
need(added===94&&modified===1&&literal===294&&hi(H,T,inverse).root===bt.root,"exact94A1M0D-full-inverse");
need(equal(A.changed_directories.slice().sort(),Object.keys(dt.directories).filter(d=>bt.directories[d]?.sha!==dt.directories[d].sha).sort()),"complete-changed-directory-domain");
for(const d of A.changed_directories){
 const q=providers["after-tree:"+d];need(q.truncated===false&&T(H,q.tree).sha===q.sha&&q.sha===dt.directories[d].sha,"fresh-changed-directory:"+d);
 if(bt.directories[d]){const r=providers["base-tree:"+d];need(r.truncated===false&&T(H,r.tree).sha===r.sha&&r.sha===bt.directories[d].sha,"fresh-before-directory:"+d);}
}
const custody=JSON.parse(F["prior-custody-result"]);
need(H.pin(F["prior-custody-result"]).git_blob==="63a7d254d0d55a9dc64cdca5129f1a6b28186a4c"&&custody.status==="PASS_ACTUAL_DATA_CUSTODY_ONLY"&&custody.current_cases===32&&custody.original_ZIP_requests===1,"prior-acquisition-completed-before-replacement");
need(custody.production_INPUT===null&&custody.current_owner===null&&custody.private_restore===false&&custody.native_acceptance===false,"prior-custody-scope-preserved");
const model=(stage,x)=>{const m=maps[stage];return x.schema===m.report_schema&&x.suite==="wrapper"&&Number.isInteger(x.count)&&typeof x.count==="number"&&x.count===36&&["failures","errors","skips","native_commands"].every(k=>typeof x[k]==="number"&&Number.isInteger(x[k])&&x[k]===0)&&x.complete===true&&x.successful===true&&equal(x.methods,m.required_case_names.map(n=>"owned_wrapper_cases.ContinuationTests."+n));};
for(const stage of order){
 const p={schema:maps[stage].report_schema,suite:"wrapper",count:36,failures:0,errors:0,skips:0,native_commands:0,complete:true,successful:true,methods:maps[stage].required_case_names.map(n=>"owned_wrapper_cases.ContinuationTests."+n)};
 need(model(stage,p),"qualified-positive-receipt:"+stage);models.push({stage,change:"complete36",accepted:true});
 for(const[k,v]of[["count",true],["count",35],["errors",1],["skips",1],["complete",false],["successful",false],["native_commands",false],["methods",p.methods.slice(1)],["methods",[...p.methods.slice(0,35),p.methods[0]]],["suite","run"]]){const q={...p,[k]:v};need(!model(stage,q),"qualified-receipt-refusal:"+stage+":"+k+":"+models.length);models.push({stage,change:k,value:v,accepted:false});}
}
need(A.ref_updates===0&&A.original_endpoint_requests===0&&A.all_current_tests===null&&A.production_DATA===null&&A.production_authority===null&&A.native_acceptance===false,"explicit-detached-source-only-scope");
return {schema:"p196.continuation144.source-and-actual-check.v1",status:"PASS_EXACT_DETACHED_FOUR_PROFILE_FIXTURE_SOURCE_ONLY",conditions:checks.length,checks,qualified_JS_models:models,upstream_SOURCE:H.pin(F["upstream-SOURCE"]),candidate:A.candidate,source_files:91,unique_fixture_blobs:40,fixture_bytes:4941483,complete_before_files:295,complete_after_files:389,added:94,modified:1,deleted:0,literal_base_leaves:294,complete_tree_inverse:true,runner_pair_spans:12,fixture_body_changes:0,production_body_changes:0,selected_profiles:order,cases_each:36,current_Python:null,actual_case_count:null,production_DATA:null,production_authority:null,current_ownership:null,native_acceptance:false,original_endpoint_requests:0,ref_updates:0,qualification:"Qualified JavaScript source/receipt models are not Python fixture execution. All144 exact case executions remain pending; same-job production gates remain separate."};
};