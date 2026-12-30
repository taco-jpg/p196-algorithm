return function(H,sourceRaw){
"use strict";const checks=[],models=[];
function ck(ok,label){checks.push({label,pass:!!ok});if(!ok)throw Error(label);}
function same(a,b){if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>same(x,b[i]));let ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));}
const S=JSON.parse(sourceRaw),R={};
for(const r of S.records){ck(!R[r.role],"unique "+r.role);ck(typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity),"whole "+r.role);R[r.role]=r;}
const required=["bundle/generation_runner.py","bundle/test_generation_runner.py","bundle/outercatalog_driver.py","bundle/generation-recipe.json","controller/bootstrap.py","controller/constants.json","controller/root-execution.template.json","author/render.js","author/hash.js","author/check.js","evidence/current-candidate.json","evidence/author-correction.json","evidence/literal-reuse.json","README.md"];
ck(same(Object.keys(R).sort(),required.slice().sort()),"complete fourteen-record domain");
ck(S.execution===null&&S.native_acceptance===null&&S.activation===null,"no runtime authority");
const C=JSON.parse(R["controller/constants.json"].complete_utf8),run=R["bundle/generation_runner.py"].complete_utf8,test=R["bundle/test_generation_runner.py"].complete_utf8,boot=R["controller/bootstrap.py"].complete_utf8,recipe=JSON.parse(R["bundle/generation-recipe.json"].complete_utf8);
ck(C.candidate.commit==="e3ce8bc1049267af93af06f58bd5b19b24052571"&&C.candidate.tree==="23ba485a7ef844776364b6a49ed00c589b7f28cc"&&C.candidate.expected_tracked_files===55772,"Main51M exact subject");
const actual=JSON.parse(R["evidence/current-candidate.json"].complete_utf8),commit=JSON.parse(actual.actual_commit.complete_provider_utf8);
ck(commit.sha===C.candidate.commit&&commit.tree.sha===C.candidate.tree,"complete actual provider join");
ck(same(commit.parents.map(x=>x.sha),["8efd942e9d2eb9140c1c02bffbe7809ea76020b0","021d1d0d21f4328ac16830c62d38280c7555dca4"]),"candidate ordered parents");
for(const[name,p]of Object.entries(C.files))ck(same(R["bundle/"+name].identity,p),"bundle selection "+name);
ck(same(C.recipe,R["bundle/generation-recipe.json"].identity)&&C.recipe.git_blob==="bdd09d36dd05585f523b9d937e8e08e47bb07dc8","literal existing recipe");
ck(same(C.supervisor,R["bundle/outercatalog_driver.py"].identity)&&C.supervisor.git_blob==="cce6969b18d8f4926751d9afee9deb9bb56573f1","literal current supervisor");
const limits=JSON.parse(run.match(/LIMITS = (\{[\s\S]+?\})\nAGGREGATE_SECONDS/)[1]);
ck(same(limits,C.limits),"declared operative limits");
ck(C.aggregate_seconds===6600&&C.job_minutes===180,"finite aggregate and job");
ck(recipe.commands.length===13,"thirteen exact recipe commands");
for(const x of recipe.commands)ck(x.argv[0]==="python3"&&x.argv[1]==="-B","Python recipe "+x.stage);
ck((test.match(/    def test_\d\d_/g)||[]).length===12,"twelve source-declared owned cases");
ck((run.match(/driver\.run_process\(/g)||[]).length===2,"two exact supervised call sites");
for(const x of ["driver.execute_work(","driver.main(","driver.validate_admission(","lake env","lean4checker "])ck(!run.includes(x),"no native/local-admission invocation "+x);
const clauses=[
"signal.setitimer(signal.ITIMER_REAL,AGGREGATE_SECONDS)",
"driver.enable_subreaper()","stream_complete","cleanup",
'state["status"]="INCOMPLETE"','"UNATTEMPTED_AFTER_BOUND"',
'unittest.TestLoader()','unittest.TextTestRunner(verbosity=2,resultclass=RecordedResult)',
'"fixture_observations":fixture_observations','"unattempted_indices":missing',
'"all_tests_passed_without_skips"','"GENERATED_NOT_REGULAR"','"UNEXPECTED_CHANGED_PATH"',
'index_env["GIT_INDEX_FILE"]','["read-tree",candidate["commit"]]',
'["add","-A","--","."]','["write-tree"]','"tracked-before.jsonl"','"tracked-after.jsonl"',
'row["matches_index"]','"SYMLINK_CHANGED"','"UNSUPPORTED_TRACKED_MODE"',
'"OUTPUT_DOMAIN_CAP"','"MISSING_PROCESS_RECEIPT"','"PUBLICATION_WITH_LINGERING_PROCESS"',
'"RESULT_CONTEXT_JOIN"','"SUCCESS_COVERAGE"','"STREAM_RECEIPT_CHANGED"','"PHASE_FALSE_PASS"',
'"OUTPUT_CHANGED_DURING_SEAL"','"complete-evidence.tar.gz"','"manifest.json"','"publication.json"',
'compresslevel=1,mtime=0','"standard"'];
for(const clause of clauses.slice(0,-1))ck(run.includes(clause),"operative source "+clause);
ck(!run.includes('"HOME":str('),"HOME unchanged");
ck(!run.includes('"GITHUB_TOKEN"')&&!boot.includes("urllib"),"no helper token or bootstrap network");
for(const clause of ['event.get("created") is False','event.get("deleted") is False','event.get("forced") is False',
'env.get("GITHUB_WORKFLOW_SHA")==sha','sha!=before["commit"]','now+10800<=expires','ast.parse(body.decode("utf-8"),filename=name)'])
 ck(boot.includes(clause),"bootstrap boundary "+clause);

const correction=JSON.parse(R["evidence/author-correction.json"].complete_utf8);
ck(correction.pairs.length===2,"two whole author correction pairs");
for(const p of correction.pairs){
 ck(same(H.pin(p.before.complete_utf8),p.before.identity)&&same(H.pin(p.after.complete_utf8),p.after.identity),"whole correction "+p.path);
 ck(same(R[p.path].identity,p.after.identity),"correction current role "+p.path);
 ck(/^[\x00-\x7f]*$/.test(p.before.complete_utf8+p.after.complete_utf8),"ASCII byte coordinates "+p.path);
 let forward=p.before.complete_utf8;
 for(const s of p.forward){ck(forward.slice(s.offset,s.offset+s.old.length)===s.old,"forward span "+p.path);forward=forward.slice(0,s.offset)+s.new+forward.slice(s.offset+s.old.length);}
 ck(forward===p.after.complete_utf8,"forward whole "+p.path);
 let inverse=p.after.complete_utf8;
 for(const s of p.inverse){ck(inverse.slice(s.offset,s.offset+s.old.length)===s.old,"inverse span "+p.path);inverse=inverse.slice(0,s.offset)+s.new+inverse.slice(s.offset+s.old.length);}
 ck(inverse===p.before.complete_utf8,"inverse whole "+p.path);
}
const render=new Function(R["author/render.js"].complete_utf8)();
const inert=render(H,sourceRaw,null,null);
ck(inert.enabled===false&&inert.root_decision===null&&inert.execution===null,"disabled rendering");
ck(inert.workflow.raw.includes("if: $"+"{{ false }}"),"inert job guard");
ck(inert.maximum_run_characters<=21000&&inert.fragments.length<=32&&inert.wire.identity.bytes<=262144,"render fit");
ck(inert.workflow.raw.includes("persist-credentials: false")&&inert.workflow.raw.includes("ref: "+C.candidate.commit),"exact full checkout");
ck(!inert.workflow.raw.includes("sparse-checkout"),"complete candidate materialization");
ck(inert.workflow.raw.includes("always() && steps.seal.outcome == 'success'")&&inert.workflow.raw.includes("p196-generation-sealed/"),"full upload gated by successful seal");
ck(inert.workflow.raw.includes("always() && steps.seal.outcome != 'success'")&&inert.workflow.raw.includes("p196-generation-failure.json"),"separate bounded failure receipt");
ck(!inert.workflow.raw.includes("GITHUB_TOKEN:")&&!inert.workflow.raw.includes("contents: write"),"read-only workflow permissions");
let fragmentText="";for(const m of inert.workflow.raw.matchAll(/raw="([A-Za-z0-9+/=]+)"\.encode\('ascii'\)/g))fragmentText+=m[1];
ck(fragmentText===H.utf8(inert.wire.raw).toBase64(),"all complete wire fragments reconstruct");
ck(run.includes("sys.path.insert(0,str(repo.resolve(strict=True)))"),"trusted repository unittest import parity");
ck(test.includes('stdout.write_bytes(b"saveX")'),"owned one-byte stream mutation");

const before={commit:"1".repeat(40),tree:"2".repeat(40)},template=JSON.parse(R["controller/root-execution.template.json"].complete_utf8);
function decision(){return {...template,enabled:true,source:H.pin(sourceRaw),source_review:H.pin("QUALIFIED OWNED MODEL ONLY\n"),main_before:before,ownership_at_issue:{agent_id:879,fences:{assembly:1,transport:1,organization:1},receipt:H.pin("OWNED MODEL NOT AUTHORITY\n")},issued_at:"2026-01-01T00:00:00Z",expires_at:"2026-01-01T08:00:00Z"};}
const model=render(H,sourceRaw,JSON.stringify(decision())+"\n",before);
ck(model.enabled&&model.workflow.raw.includes("github.event.before == '"+before.commit+"'")&&model.workflow.raw.includes("github.event.created == false"),"qualified exact-before model");
ck(model.workflow.raw.includes('paths: ["'+C.workflow_path+'"]')&&!model.workflow.raw.includes("workflow_dispatch"),"self-path push-only model");
ck(model.maximum_run_characters<=21000&&model.wire.identity.bytes<=262144,"bound model fit");
function reject(name,make){let rejected=false;try{make();}catch(_){rejected=true;}models.push({name,rejected,scope:"pure-JavaScript owned renderer model; no Python, authority or activation"});ck(rejected,"reject "+name);}
reject("partial decision",()=>render(H,sourceRaw,JSON.stringify(decision()),null));
reject("partial before",()=>render(H,sourceRaw,null,before));
const mutations=[
["wrong candidate",d=>d.candidate={...d.candidate,commit:"3".repeat(40)}],
["wrong recipe",d=>d.recipe={...d.recipe,bytes:1}],
["wrong supervisor",d=>d.supervisor={...d.supervisor,bytes:1}],
["altered limits",d=>d.limits={...d.limits,cpu_seconds:1201}],
["disabled decision",d=>d.enabled=false],
["wrong source",d=>d.source=H.pin("another source")],
["missing review",d=>d.source_review=null],
["remote write",d=>d.remote_ref_writes=1],
["native command",d=>d.native_commands=1],
["extra route field",d=>d.workflow_dispatch=true],
["wrong owner",d=>d.owner_agent_id=301],
["missing ownership",d=>d.ownership_at_issue=null],
["zero fence",d=>d.ownership_at_issue={...d.ownership_at_issue,fences:{assembly:0,transport:1,organization:1}}],
["different before",d=>d.main_before={...before,commit:"4".repeat(40)}],
["short window",d=>d.expires_at="2026-01-01T00:01:00Z"],
["oversized window",d=>d.expires_at="2026-01-03T00:00:00Z"]
];
for(const [name,mutate]of mutations)reject(name,()=>{const d=decision();mutate(d);return render(H,sourceRaw,JSON.stringify(d),before);});
return {schema:C.schema+".source-check",source:H.pin(sourceRaw),checks,check_count:checks.length,qualified_renderer_models:models,model_count:models.length,failures:checks.filter(x=>!x.pass),inert:{workflow:inert.workflow.identity,selection:inert.selection.identity,wire:inert.wire.identity,fragments:inert.fragments.length,maximum_run_characters:inert.maximum_run_characters},current_python_cases:null,current_generation:null,native_acceptance:null};
};