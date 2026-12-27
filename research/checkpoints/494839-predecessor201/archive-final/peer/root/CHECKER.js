function reviewArchive(C,H){
const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>records.push({name,pass:!!pass}),peq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const A=C.api.value,I=C.inputs.value,F=C.fixture.text,W=C.workflow.text,files={"tests.py":C.fixture,"reference/reader.py":C.reader},bs=Object.fromEntries(Object.entries(files).map(([k,v])=>[k,H.utf8(v.text)]));
ck("complete67 API",A.own_top.length===29&&A.own_class_methods.length===9&&A.called_top.length===21&&A.called_class_methods.length===8);
for(const group of ["own_top","own_class_methods","called_top","called_class_methods"])for(const d of A[group]){
ck(group+" source "+d.name,peq(files[d.source_file].pin,d.source_pin));
ck(group+" range "+d.name,eq(bs[d.source_file].slice(d.start_byte,d.end_byte),H.utf8(d.full))&&d.end_byte-d.start_byte===H.utf8(d.full).length);
ck(group+" reconstruction "+d.name,d.full===d.type+d.separator+d.body);
for(const k of ["full","type","body"])ck(group+" "+k+" "+d.name,peq(H.pin(d[k]),d[k+"_pin"]));}
const oldMarker='"COMPLETE_EXISTING_ARCHIVE_AND_ALL17_MEMBERS_RETAINED"',newMarker='"COMPLETE_EXISTING_ARCHIVE_AND_ALL17_MEMBERS_RETAINED_IN_GIT"';
ck("two literal whole inverse",C.oldFixture.text.split(oldMarker).length===3&&C.oldFixture.text.split(oldMarker).join(newMarker)===F&&F.split(newMarker).join(oldMarker)===C.oldFixture.text);
for(const o of C.fixtureDelta.value.operations){ck("old offset"+o.ordinal,C.oldFixture.text.slice(o.before_offset,o.before_offset+o.before.length)===o.before);ck("new offset"+o.ordinal,F.slice(o.after_offset,o.after_offset+o.after.length)===o.after);}
ck("reader exact success marker",C.reader.text.includes(newMarker)&&!F.includes(oldMarker));
const r=C.fixtureWhole.value.operations[0];ck("complete previous fixture replacement",C.fixtureWhole.value.operations.length===1&&r.offset===0&&r.old===C.baselineFixture.text&&r.new===C.oldFixture.text);
function fields(label,before,after,ops,bo,ao){
let v=JSON.parse(before);for(const o of ops){const k=o.key||o.field;ck(label+" old "+k,o.before_present===false?!Object.hasOwn(v,k):eq(v[k],o.before));if(o.after_present===false)delete v[k];else v[k]=o.after;}
if(ao)v=Object.fromEntries(ao.map(k=>[k,v[k]]));ck(label+" forward",JSON.stringify(v,null,2)+"\n"===after);
v=JSON.parse(after);for(const o of [...ops].reverse()){const k=o.key||o.field;ck(label+" new "+k,o.after_present===false?!Object.hasOwn(v,k):eq(v[k],o.after));if(o.before_present===false)delete v[k];else v[k]=o.before;}
if(bo)v=Object.fromEntries(bo.map(k=>[k,v[k]]));ck(label+" reverse",JSON.stringify(v,null,2)+"\n"===before);}
function reps(label,before,after,ops){let t=before;for(const[n,o]of ops.entries()){ck(label+" count"+n,t.split(o.before).length-1===(o.count??o.occurrences??1));t=t.split(o.before).join(o.after);}ck(label+" forward",t===after);for(const[n,o]of [...ops].reverse().entries()){ck(label+" reversecount"+n,t.split(o.after).length-1===(o.count??o.occurrences??1));t=t.split(o.after).join(o.before);}ck(label+" reverse",t===before);}
const T=C.templateInverse.value;
fields("template38",C.oldInputs.text,C.templateInputs.text,T.input_operations,T.before_key_order,T.after_key_order);
reps("workflow17",C.oldWorkflow.text,C.templateWorkflow.text,T.workflow_operations);
fields("literal3",C.templateInputs.text,C.previousInputs.text,C.literalInverse.value.input_fields);reps("digest1",C.templateWorkflow.text,C.previousWorkflow.text,[C.literalInverse.value.workflow_change]);
fields("correction2",C.previousInputs.text,C.inputs.text,C.controlDelta.value.input_operations);reps("digest2",C.previousWorkflow.text,W,[C.controlDelta.value.workflow_operation]);
ck("38/17",T.input_operations.length===38&&T.workflow_operations.length===17);
for(const d of A.own_top.filter(x=>/^test_0[1-6]_/.test(x.name)))ck("unchanged firsthalf "+d.name,C.oldApi.value.own_top.find(x=>x.name===d.name).full===d.full);
for(const[k,o]of [["source",C.fixture],["reader",C.reader],["contract",C.contract]])ck("API pin "+k,peq(A[k],o.pin));
ck("operative pins",peq(I.tests,C.fixture.pin)&&peq(I.reader,C.reader.pin)&&peq(I.contract,C.contract.pin));
ck("inert bindings",I.ready===false&&I.fixture_peer===null&&I.source_stage_commit===null&&I.source_stage_tree===null);
ck("nine bindings",Object.keys(I.bindings).length===9);for(const[n,p]of Object.entries(I.bindings))ck("history "+n,F.includes(p.git_blob)&&F.includes(p.sha256)&&C.reader.text.includes(p.git_blob)&&C.reader.text.includes(p.sha256));
ck("same17 members",I.expected_members.length===17&&new Set(I.expected_members).size===17&&eq(I.expected_members,C.templateInputs.value.expected_members));
ck("one existing archive",I.target.recovery_run_id===52085632583&&I.target.artifact_id===17965264935&&I.target.archive_bytes===16774812&&I.target.archive_sha256==="900f3c5f46a31f12aed86a31020a7d66081d0cf7a8e36f87c48b867ef6faa8ea"&&I.maximum_current_archive_requests===1&&I.current_archive_transfer_ordinal===2);
ck("no broadened scope",I.original_job_log_requests===0&&I.Lean_invocations===0&&I.source_invocations===0&&I.authorization.automatic_retries===0&&I.authorization.raw_object_decodes===0&&I.authorization.Git_ref_changes===0&&I.authorization.Git_commit_or_tree_changes===0&&I.retention.proof_or_object_acceptance===false&&I.retention.ledger_adoption===false);
ck("first unknown retained",I.authorization.first_original_log_outcome==="UNKNOWN_NO_BYTES_RETURNED");
const names=A.own_top.filter(x=>/^test_\d\d_/.test(x.name)).map(x=>x.name),match=F.match(/TESTS = \(([\s\S]*?)\n\)/);
ck("fixed12 dispatch",names.length===12&&match&&eq(match[1].split(",").map(x=>x.trim()).filter(Boolean),names)&&I.required_synthetic_tests===12);
ck("forbidden IO tracked",F.includes("and not FORBIDDEN_ATTEMPTS")&&F.includes("with deny_external_io():"));
const S=C.semantic.value;ck("complementary332+20",S.status==="CLOSED_SOURCE_REVIEW_FIXED12_EXECUTION_PENDING"&&S.counts.static_identity_and_delta_checks===332&&S.counts.semantic_pass===20&&S.counts.unresolved_blockers===0&&peq(S.fixture,C.fixture.pin)&&peq(S.reader,C.reader.pin));
for(const token of [I.branch,"contents: write","actions: read","cancel-in-progress: false","timeout-minutes: 30","fetch-depth: 3","persist-credentials: false","if: always()","retention-days: 90","compression-level: 0","overwrite: false","ast.parse",'cfg["required_synthetic_tests"] != 12','cfg["maximum_current_archive_requests"] != 1','cfg["original_job_log_requests"] != 0',"120s python3","20m python3","ulimit -v 2097152","resource.RLIMIT_AS",'cfg["bindings"].items()','("FIXTURE_PEER.json", "fixture_peer")'])ck("workflow "+token,W.includes(token));
ck("workflow digest",W.includes("P196_INPUTS_SHA256: "+C.inputs.pin.sha256));ck("fixture before credentials",W.indexOf("120s python3")<W.indexOf("GH_TOKEN:")&&W.indexOf("GH_TOKEN:")<W.indexOf("20m python3"));
ck("exact deadlines",I.limits.stream_wall_seconds===180&&I.limits.http_timeout_seconds===30&&I.limits.hash_wall_seconds===60&&I.limits.controller_wall_seconds===1080&&I.limits.outer_wall_minutes===20&&I.limits.job_wall_minutes===30);
return{schema:"p196-archive12-root-source-control-comparison-v1",status:records.every(x=>x.pass)?"PASS_COMBINED_SOURCE_REVIEW_EXECUTION_PENDING":"FAIL",checks:records.length,failures:records.filter(x=>!x.pass),records,current:{fixture:C.fixture.pin,reader:C.reader.pin,api:C.api.pin,inputs:C.inputs.pin,workflow:C.workflow.pin},semantic_peer:C.semantic.pin,actions:{AST:0,fixture:0,reader:0,archive:0,native:0}};}
