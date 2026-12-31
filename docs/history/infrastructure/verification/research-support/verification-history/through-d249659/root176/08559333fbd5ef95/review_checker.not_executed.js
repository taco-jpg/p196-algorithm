"use strict";
const H=new Function(I.hash_helper.body)(),checks=[];
const normalize=v=>Array.isArray(v)?v.map(normalize):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,normalize(v[k])])):v;
const eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
const need=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}: {})});
const raw=v=>v.body===undefined?v.raw:v.body;
const pin=(n,v)=>need(n+" complete bytes/SHA256/Git",eq(H.pin(raw(v)),v.pin),v.pin);
const has=(n,s,x)=>need(n,s.replace(/\s+/g," ").includes(x.replace(/\s+/g," ")),x);
const lacks=(n,s,x)=>need(n,!s.includes(x),x);
const before=(n,s,a,b)=>need(n,s.indexOf(a)>=0&&s.indexOf(b)>s.indexOf(a),{a,b});
const part=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);return i<0?"":s.slice(i,j<0?s.length:j);};
for(const [k,v] of Object.entries(I.selected))pin("selected "+k,v);
for(const [k,v] of Object.entries(I.original))pin("original "+k,v);
for(const [k,v] of Object.entries(I.evidence))pin("evidence "+k,v);
pin("public owner policy",I.owner_policy);
const B=raw(I.selected.bootstrap),W=raw(I.selected.workflow),C=JSON.parse(raw(I.selected.disabled_config));
const O=JSON.parse(raw(I.original.disabled_config)),M=JSON.parse(raw(I.original.manifest));
const R=raw(I.original.runner),P=raw(I.original.prepare),T=raw(I.original.nine_tests);
const targets=JSON.parse(raw(I.original.targets)),closed=JSON.parse(raw(I.original.closed));
need("original124/1/125/193 scope",eq([M.provider_count,M.target_count,M.node_count,M.project_edges],[124,1,125,193]));
need("23 unique original input files",M.files.length===23&&new Set(M.files.map(x=>x.name)).size===23);
need("closed124 reused",closed.provider_count===124&&closed.rows.length===124);
need("sole original a0 target",targets.length===1&&targets[0].source_git_sha1===M.source_git_blob&&M.source_git_blob==="3c9a58a9b06971dcd8228fa4a5c798704f44dbde");
need("full2 plus predicate1 and3/0/3/3 queries",eq([targets[0].public_theorem_declarations,targets[0].predicate_declarations,targets[0].literal_declarations],[2,1,3])&&eq([targets[0].source_queries.length,0,targets[0].imported_axiom_queries.length,targets[0].audit_queries.length],[3,0,3,3]));
need("zero pending suppliers and no provider execution",targets[0].provider_scope.pending===0&&!targets[0].provider_scope.provider_execution_permitted);
const changes=Array.from(new Set([...Object.keys(O),...Object.keys(C)])).filter(k=>!eq(O[k],C[k])).sort();
need("only nine declared bootstrap config keys changed",eq(changes,["status","approved_workflow_sha256","current_control_review_pin","qualification","expected_before","bootstrap_review_pin","owner_task_review_pin","claim_receipt_pin","owner_policy_consent"].sort()),changes);
need("disabled with actual task fields null",C.enabled===false&&C.task===null&&C.activation_id===null&&C.approved_task_id===null&&C.approved_preparation_commit===null&&C.expected_before===null&&C.bootstrap_review_pin===null&&C.owner_task_review_pin===null&&C.claim_receipt_pin===null&&C.required_actor.owner===null&&C.required_actor.agentNumber===null);
for(const k of ["limits","runner_budget_seconds","provider_restoration","required_leaf_actions","prior_accounting","accepted_registry_pin","consumed_ledger_pin","artifact_transport","current_source_review_pin","target_order"])need("original policy unchanged: "+k,eq(C[k],O[k]));
need("600s8GiB oneCPU750s",C.limits.wall_seconds===600&&C.limits.cpu_seconds===600&&C.limits.memory_bytes===8589934592&&C.limits.cpu_count===1&&C.runner_budget_seconds===750);
need("selected workflow hash bound",C.approved_workflow_sha256===I.selected.workflow.pin.sha256);
need("current receiver review binding",eq(C.current_control_review_pin,[I.original.distinct_receiver_review.pin.bytes,I.original.distinct_receiver_review.pin.sha256]));
const rr=JSON.parse(raw(I.original.distinct_receiver_review));
need("Root actual a0 receiver review reused",rr.status==="PASS_A0_CORE124_RECEIVER_CONTROL_REVIEW"&&rr.failed===0&&rr.provider_count===124&&rr.candidate_runner_sha256===I.original.runner.pin.sha256);
has("owner separately accepts resource envelope",raw(I.owner_policy),"preserve the reviewed donor envelope600s/8GiB/one CPU");
has("owner policy issues no reservation",raw(I.owner_policy),"No controller PASS, invocation, reservation or registry promotion is asserted.");

for(const token of [I.original.manifest.pin.sha256,I.original.manifest.pin.git_blob,I.original.distinct_receiver_review.pin.sha256,I.original.distinct_receiver_review.pin.git_blob,I.original.runner.pin.sha256,M.source_git_blob])has("bootstrap exact pin "+token.slice(0,12),B,token);
for(const x of ['need(identity(raw) == tuple(pin)','"Duplicate JSON key"','errors="strict"','"Noncanonical path"','with path.open("xb")'])has("input validation "+x,B,x);
const owner=part(B,"def validate_owner_binding(","\ndef main");
for(const x of [
'review["status"] == "PASS_CURRENT_A0_OWNER_TASK_AND_CONSUMPTION"',
'review["source_git_blob"] == SOURCE_GIT',
'review["required_actor"] == activation["required_actor"]',
'review["task"] == activation["task"]',
'review["deduplication"] == activation["deduplication"]',
'len(keys) <= 8','re.fullmatch(r"[A-Za-z0-9_]{1,80}", key)',
'key in task','need(task == activation["task"]',
'task["status"] == "active" and task["resultEventId"] is None',
'type(task["fence"]) is int and task["fence"] >= 1',
'type(task["expiresAt"]) is int and now_ms < task["expiresAt"]',
'review["observed_unix_ms"] <= now_ms < task["expiresAt"]',
'isinstance(review["evidence"], list) and review["evidence"]'])has("owner receipt "+x,owner,x);
for(const x of ["selected_target_scope_checked","no_other_selected_target_launch_active","no_observed_selected_target_acceptance","current_core_source_consumption_checked","frozen_native59_cohort_unchanged"])has("fresh owner/consumption requirement "+x,owner,'"'+x+'"');
for(const x of ['os.environ.get("GITHUB_REPOSITORY") == REPOSITORY','os.environ.get("GITHUB_REF_NAME") == "main"','os.environ.get("GITHUB_EVENT_NAME") == "push"','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"','need(re.fullmatch("[0-9a-f]{40}", commit)','event["before"] == activation["expected_before"]','event["after"] == commit and event["ref"] == "refs/heads/main"','not event.get("forced", False) and not event.get("deleted", False)','activation["enabled"] is True','len(manifest["files"]) == 23','len({row["name"] for row in manifest["files"]}) == 23','row["mode"] == "100644"','ALIASES.get(name, name), row["pin"]["bytes"], row["pin"]'])has("entry binding "+x,B,x);
const fetchBody=part(B,"    def fetch(","    save()\n    try:");
has("same actual commit public URL",fetchBody,'REPOSITORY + "/" + commit + "/" + path');
has("bounded raw reads",fetchBody,'response.read(limit + 1)');
has("bootstrap total120s origin",fetchBody,'started + 120 * 10**9');
lacks("public download has no authorization header",fetchBody,"Authorization");
lacks("no Serotine caller",B,"serotine");
for(const x of ['bootstrap_review["status"] == "PASS_A0_CORE124_MAIN_BOOTSTRAP_REVIEW"','bootstrap_review["bootstrap_sha256"] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest()','bootstrap_review["workflow_sha256"] == activation["approved_workflow_sha256"]','bootstrap_review["failed"] == 0','owner_review["claim_receipt_pin"] == activation["claim_receipt_pin"]'])has("review binding "+x,B,x);
need("owner receipt checked twice",(B.match(/validate_owner_binding\(activation, owner_review, receipt, time\.time_ns\(\) \/\/ 10\*\*6\)/g)||[]).length===2);
before("pure before original validator",B,"result = subprocess.run","receiver.validate_activation");
before("validator before native exec",B,"receiver.validate_activation","os.execv");
has("same monotonic start",B,'started = entry["started_monotonic_ns"]');
has("original runner same start",R,'self.start_ns = bootstrap["started_monotonic_ns"]');
has("original30s final reserve",R,'"finalization_reserve_seconds": 30');
has("pure separate from fresh native work",B,'pure = root / "pure-preparation"');
has("original native fresh work",R,'self.work.mkdir(exist_ok=False)');
has("frozen inputs fresh directory",B,'frozen.mkdir(exist_ok=False)');
has("pure explicit environment no token",B,'("PATH", "LANG", "LC_ALL", "HOME", "TMPDIR", "SYSTEMROOT")');

for(const x of ['str(frozen / "prepare_receiver.py")','"--packet", str(frozen), "--manifest-sha256", MANIFEST_PIN[1]','"--stage-root", str(pure)','cwd=frozen, env=env','timeout=min(75, max(1, (started + 120*10**9-time.monotonic_ns())/10**9))','check=False'])has("preparer interface "+x,B,x);
for(const x of ['prep["status"] == "PASS_PURE_PREPARATION_UNACTIVATED"','prep["test_exit_code"] == 0','prep["manifest_sha256"] == MANIFEST_PIN[1]','rb"(?m)^Ran 9 tests? in "','rb"(?m)^OK\\s*$"','"PASS_ORIGINAL_NINE"'])has("actual original tests gate "+x,B,x);
has("original isolated nine-test command",P,'[sys.executable,"-I",str(root/"test_receiver_context.py")]');
has("original preparer disabled-only",P,'config["enabled"] is False and config["task"] is None');
has("original preparation peer-null requirement",P,'config["current_control_review_pin"] is None');
need("nine unchanged original test methods",(T.match(/^    def test_/gm)||[]).length===9);
const copied=part(B,'        for name in ("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"','        specification =');
need("no disabled config overwrites actual activation",!copied.includes('"ACTIVATION.json"')&&copied.includes('"CURRENT_SOURCE_REVIEW.json"')&&copied.includes('"CONSUMED710.json"'));
has("deadline before entry",B,'need(time.monotonic_ns() < started + 120*10**9, "Bootstrap deadline before entry")');
has("failure cannot claim native success",B,'"FAILED_BOOTSTRAP_NO_NATIVE"');
has("bounded failure detail",B,'observation["error"] = str(error)[:4000]');
const delta=JSON.parse(raw(I.correction.record));
let restored=B;
for(const r of [...delta.source_replacements].reverse()){need("selected timeout replacement unique",restored.split(r.new).length===2);restored=restored.replace(r.new,r.old);}
need("timeout source inverse exact original",restored===raw(I.correction.original_bootstrap));
let wf=W;for(const r of [...delta.workflow_replacements].reverse())wf=wf.split(r.new).join(r.old);
need("workflow inverse exact original",wf===raw(I.correction.original_workflow));
const cc=JSON.parse(raw(I.correction.original_config)),cx=Object.keys(C).filter(k=>!eq(C[k],cc[k]));
need("config successor only workflow digest",eq(cx,["approved_workflow_sha256"]));
need("one contiguous timeout-custody replacement",delta.source_replacements.length===1&&delta.actual_timeout_observed===false);
for(const x of ['with producer_log.open("xb") as output:','stdout=output, stderr=subprocess.STDOUT','except subprocess.TimeoutExpired:','"PURE_PRODUCER_TIMEOUT_TEST_ENTRY_UNCONFIRMED"','observation["pure_producer_timed_out"] = True','finally:','producer_log.stat().st_size <= 1024*1024','identity(producer_log.read_bytes())','observation["original_test_log_present"]','"PURE_PRODUCER_FAILED_TEST_ENTRY_UNCONFIRMED"'])has("timeout/output custody "+x,B,x);
before("persistent log opened before process",B,'with producer_log.open("xb") as output:',"result = subprocess.run");
before("finally preserves available evidence before PASS gate",B,'finally:',"need(result.returncode == 0");
lacks("selected producer no PIPE stdout capture",part(B,'producer_log = control','need(result.returncode == 0'),"stdout=subprocess.PIPE");
for(const x of ['branches: [main]',I.packet+'/ACTIVATION.json','contents: read','actions: read','cancel-in-progress: false',"github.run_attempt == 1",'timeout-minutes: 14','timeout-minutes: 13','if: always()','timeout-minutes: 1','actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02','if-no-files-found: error','retention-days: 90'])has("workflow "+x,W,x);
for(const x of ["workflow_dispatch","pull_request:","contents: write","actions: write","git push"])lacks("no alternate route "+x,W,x);
has("workflow fetch actual commit",W,'commit + "/" + path');
has("workflow exact bootstrap hash",W,I.selected.bootstrap.pin.sha256);
has("workflow exact bootstrap length",W,String(I.selected.bootstrap.pin.bytes));
has("workflow origin before fetch",W,'"started_monotonic_ns": started');
has("workflow token original key",W,"A0_ACTIONS_TOKEN: $"+"{{ secrets.GITHUB_TOKEN }}");
has("artifact exact evidence root",W,'$'+'{{ runner.temp }}/p196-direct196-a0-core124/evidence');
for(const x of ["compile","default_replay","imported_axiom_audit","full_literal_audit"])has("literal runner action "+x,R,'"'+x+'"');
has("official checker fixed commit",R,"e11f65c651edd58d68ba260015d2bfde5102cd7f");
has("provider carrier fixed commit",R,"d8aa739bc89d3623152fb03df8ecd041d0022760");
has("no provider mathematical credit",R,'"provider_mathematical_credit": 0');
has("runner every-stage lease check",R,"self.check_lease()");

const aliases={"MANIFEST.json":"MANIFEST.json.txt","CLOSED_ACCEPTED_OBJECT_MANIFEST.json":"CLOSED_ACCEPTED_OBJECT_MANIFEST.json.txt"};
const tr=I.git.packet_recursive.value.tree,blobs=tr.filter(x=>x.type==="blob");
need("actual selected packet30 regular leaves",blobs.length===30&&blobs.every(x=>x.mode==="100644"));
need("no executable activation leaf",!tr.some(x=>x.path==="ACTIVATION.json"));
for(const row of M.files){
 const path=aliases[row.name]||row.name,got=blobs.find(x=>x.path===path);
 need("original tree path "+row.name,!!got&&got.mode===row.mode&&got.sha===row.pin.git_blob&&got.size===row.pin.bytes,{got,expected:row});
}
for(const [k,path] of Object.entries(I.selected_paths)){
 const ex=I.selected[k].pin,got=path.startsWith(".github/")?I.git.workflow_row:blobs.find(x=>x.path===path);
 need("selected mode/blob/size "+k,!!got&&got.mode==="100644"&&got.type==="blob"&&got.sha===ex.git_blob&&got.size===ex.bytes,{got,expected:ex});
}
const gc=I.git.commit.value,cmp=I.git.compare;
need("actual selected commit",gc.sha===I.candidate.commit);
need("actual sole parent",gc.parents.length===1&&gc.parents[0].sha===I.candidate.parent);
need("actual selected tree",gc.tree.sha===I.candidate.tree);
need("normal one-child comparison",cmp.status==="ahead"&&cmp.ahead_by===1&&cmp.behind_by===0&&cmp.total_commits===1);
need("exact31 additions no removals",cmp.files.length===31&&cmp.files.every(x=>x.status==="added"&&x.deletions===0));
need("compare equals packet30 plus workflow",eq(cmp.files.map(x=>x.filename).sort(),[...blobs.map(x=>I.packet+"/"+x.path),I.workflow_path].sort()));
for(const [label,t] of Object.entries(I.git.trees)){
 const v=t.value,segments=[];
 for(const e of v.tree){
  segments.push(H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"));
  segments.push(Uint8Array.from(e.sha.match(/../g).map(s=>parseInt(s,16))));
 }
 const n=segments.reduce((s,x)=>s+x.length,0),hdr=H.utf8("tree "+n+"\0"),buf=new Uint8Array(hdr.length+n);
 buf.set(hdr);let offset=hdr.length;for(const x of segments){buf.set(x,offset);offset+=x.length;}
 need("Git tree binary identity "+label,H.sha1(buf)===v.sha&&!v.truncated,v.sha);
}
const prep=JSON.parse(raw(I.evidence.preparation)),pr=JSON.parse(raw(I.evidence.actual_pure)),pl=raw(I.evidence.pure_test_log);
need("actual nine-test log PASS and exact pin",prep.status==="PASS_PURE_PREPARATION_UNACTIVATED"&&prep.test_exit_code===0&&eq(prep.test_output_pin,H.pin(pl))&&/^Ran 9 tests in /m.test(pl)&&/^OK\s*$/m.test(pl));
need("actual prep used all original files",eq(prep.inputs,M.files.map(x=>({name:x.name,pin:x.pin}))));
need("actual prep zero native/provider actions",prep.native_actions===0&&prep.provider_downloads===0&&prep.provider_builds===0&&prep.provider_replays===0);
need("actual producer exited zero",pr.returncode===0&&pr.native_actions===0);
const sg=JSON.parse(raw(I.evidence.guard_result)),gl=raw(I.evidence.guard_log),gt=raw(I.evidence.guard_tests);
need("actual synthetic guard ten-test log bound",sg.returncode===0&&sg.status==="PASS"&&sg.log_bytes===H.pin(gl).bytes&&sg.log_sha256===H.pin(gl).sha256&&/^Ran 10 tests in /m.test(gl)&&/^OK\s*$/m.test(gl));
need("synthetic fixtures no actual task",(gt.match(/^    def test_/gm)||[]).length===10&&gt.includes("FIXTURE_NOT_A_SERVICE_TASK")&&gt.includes("FIXTURE_NOT_AN_OWNER")&&!raw(I.selected.disabled_config).includes("FIXTURE_"));
const wy=JSON.parse(raw(I.evidence.workflow_checks));
need("actual YAML/inline AST15 receipt",wy.status==="PASS"&&wy.passed===15&&wy.failed===0&&wy.python_inline==="AST_PARSE_PASS"&&wy.native_actions===0&&wy.task_claims===0);
need("unchanged owner validator transfers original10-test evidence",part(B,"def validate_owner_binding(","\ndef main")===part(raw(I.correction.original_bootstrap),"def validate_owner_binding(","\ndef main"));
return {schema:"p196.a0.bootstrap.distinct-source-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Independent JavaScript source/identity/integration checks. Python execution receipts are attributed to Env; this reviewer performs no Python/native/task/provider/artifact/ref action."};
