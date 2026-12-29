return function checkFixture50(H, input, built) {
"use strict";
const checks=[],models=[];
function check(ok,label,detail){checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);}
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object"){let o={};for(const k of Object.keys(v).sort())o[k]=sort(v[k]);return o;}return v;}
const canon=v=>JSON.stringify(sort(v))+"\n",same=(a,b)=>canon(a)===canon(b);
const rec=Object.fromEntries(built.records.map(r=>[r.path,r])),old=input.before;
for(const r of built.records)check(same(H.pin(r.complete_utf8),r.identity),"Complete current body "+r.path);
const R=rec["controller/run.py"].complete_utf8,P=rec["controller/publish.py"].complete_utf8,W=rec["workflow/infrastructure-probe.yml"].complete_utf8;
const M=JSON.parse(rec["controller/manifest.json"].complete_utf8),B=JSON.parse(rec["controller/subjects.json"].complete_utf8),C=JSON.parse(rec["templates/Root-controls.json"].complete_utf8);
const beforeM=JSON.parse(old["controller/manifest.json"]);
function defs(s){const x=[...s.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return Object.fromEntries(x.map((m,i)=>[m[1],s.slice(m.index,i+1<x.length?x[i+1].index:s.search(/^if __name__ ==/m)).trimEnd()]));}
const rd=defs(R),ro=defs(old["controller/run.py"]),pd=defs(P),po=defs(old["controller/publish.py"]);
check(Object.keys(rd).length===30&&Object.keys(pd).length===15,"All existing45 top-level declarations");
const literalR=["need","pin","triple","pairs","parsed","encoded","clean_path","read_file","file_pin","write_new","clock","mark_interrupt","alive","kill","limits","git_value","control_pin","controller_snapshot","subject_snapshot","require_maintenance_scope","tree_hash"];
for(const name of literalR)check(rd[name]===ro[name],"Literal runner function "+name);
for(const name of ["need","pin","triple","pairs","parsed","encoded","clean_path","read_file","write_new","clock","emit","expired","post_blob"])check(pd[name]===po[name],"Literal publisher function "+name);
const schema=s=>s.replaceAll("p196.chained-progress-source-fixtures","p196.final11-source-fixtures");
check(schema(rd.execute)===ro.execute,"Complete supervisor execute literal except result schema");
check(schema(rd.authorize)===ro.authorize,"Complete controller authorization literal except result schema");
check(schema(rd.skipped)===ro.skipped,"Complete skipped result literal except schema");
check(schema(rd.phase_run).replace("all three suites","both Final11 suites")===ro.phase_run,"Complete per-child execution literal except schema and truthful label");
check(schema(rd.main).replaceAll("p196-chained-progress-source-fixtures-","p196-final11-source-fixtures-")===ro.main,"Main supervisor unchanged except isolated directory");
check(R.includes('PARENT = "1f1939907a2da3fd91bcda1b6eea56559753484d"')&&P.includes('PARENT = "1f1939907a2da3fd91bcda1b6eea56559753484d"'),"Exact accepted parent both producers");
for(const body of [R,P]){check(body.includes('BRANCH = "maintenance/subject-migration-chained-progress-fixtures301"'),"Current fixed branch");
check(body.includes('FENCES = {"assembly": 29, "transport": 31, "organization": 35}'),"Exact planned ownership");
check(body.includes('event["before"] == "0" * 40')&&body.includes('event["created"] is True')&&body.includes('event["forced"] is False'),"First-create event predicates");
check(body.includes('0 < (')&&body.includes('total_seconds() <= 7200'),"Existing finite authority window");}
for(const [path,pair]of built.correspondence.pairs.map(p=>[p.path,p])){
check(same(pair.before.identity,H.pin(pair.before.complete_utf8))&&same(pair.after.identity,H.pin(pair.after.complete_utf8)),"Whole paired identities "+path);
let v=pair.before.complete_utf8;
for(let i=0;i<pair.forward.length;i++){const s=pair.forward[i];check(v.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Forward span "+path+" #"+i);v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);}
check(v===pair.after.complete_utf8&&v===rec[path].complete_utf8,"Whole forward "+path);
for(let i=0;i<pair.inverse.length;i++){const s=pair.inverse[i];check(v.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Inverse span "+path+" #"+i);v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);}
check(v===pair.before.complete_utf8&&v===old[path],"Whole predecessor inverse "+path);
}
check(B.schema==="p196.chained-progress-source-fixtures.subject-bundle.v1"&&R.includes('"'+B.schema+'"'),"Exact bundle schema matches parser");
check(B.files.length===22&&new Set(B.files.map(r=>r.path)).size===22,"Exact22 unique aliases");
check(new Set(B.files.map(r=>r.identity.git_blob)).size===17,"Exact17 unique bodies");
check(same(B.files,input.files),"All complete selected bodies literal");
check(same(M.subject_files,B.files.map(({path,mode,identity})=>({path,mode,identity}))),"Exact complete subject manifest");
check(same(M.subjects,rec["controller/subjects.json"].identity)&&M.subjects.bytes<=2097152,"Whole bundle pin and unchanged2MiB cap");
for(const r of B.files){check(same(H.pin(r.complete_utf8),r.identity),"Whole selected body "+r.path);check(r.mode==="100644"&&r.identity.bytes<=1048576&&!r.path.split("/").includes("..")&&/^(consumer19|full-continuation|final11)\/[A-Za-z0-9_./-]+$/.test(r.path),"Safe bounded alias "+r.path);}
check(rec["controller/manifest.json"].complete_utf8===canon(M),"Exact compact sorted canonical manifest");
check(same(M.runner,rec["controller/run.py"].identity)&&same(M.publisher,rec["controller/publish.py"].identity),"Current executable pins");
const caps=JSON.parse(JSON.stringify(M.caps));caps.selected_output_files=12;caps.selected_output_posts=13;
check(same(caps,beforeM.caps),"Every unrelated numeric cap literal");
check(M.caps.selected_output_files===15&&M.caps.selected_output_posts===16,"Actual selected publication geometry");
check(M.outputs.length===15&&new Set(M.outputs).size===15&&M.outputs.length<=20&&16<=21,"Finite output whitelist within old caps");
check(P.includes('len(names) == 15 and len(set(names)) == 15 and len(names) <= 20'),"Publisher exact15 guard");
check(P.includes('total <= 12 * MIB')&&P.includes('len(calls) < 21')&&P.includes('DEADLINE = time.monotonic() + 180'),"Unchanged aggregate/request/time gates");
check(M.subject_selection.expected_fixture_methods===50&&M.subject_selection.phase_groups===3&&M.subject_selection.child_invocations===3,"Exact three children and50");
check(same(M.phases.map(p=>p.name),["consumer-progress","final11-fresh","final11-progress"]),"Exact phase order");
const expectedCounts=[19,14,17],expectedClasses=["ContinuationConsumerTests","CurrentFullSourceFixtures","Final11ProgressAdmissionTests"];
const phasePaths=["consumer19/test_continuation_consumer.py","final11/source-tests/test_final11_fresh_scope.py","final11/source-tests/test_final11_progress_admission.py"];
const allIDs=[];
for(let i=0;i<3;i++){
const phase=M.phases[i],body=B.files.find(r=>r.path===phasePaths[i]);
const methods=[...body.complete_utf8.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]).sort();
check(methods.length===expectedCounts[i]&&same(phase.methods,methods),"Actual source method set "+phase.name);
check(phase.class===expectedClasses[i]&&body.complete_utf8.includes("class "+phase.class+"("),"Exact fixture class "+phase.name);
check(phase.source===body.path&&same(phase.source_identity,body.identity),"Exact fixture source pin "+phase.name);
check(same(phase.argv,["-I","-B",body.path,...(i===1?["-v"]:[])])&&phase.cwd===".","Exact isolated argv "+phase.name);
check(phase.wall===45&&phase.cpu===45&&phase.term===2&&phase.reap===3&&phase.FSIZE===1048576,"Exact unchanged child limits "+phase.name);
for(const name of methods)allIDs.push(phase.source+"::"+phase.class+"."+name);
}
check(allIDs.length===50&&new Set(allIDs).size===50,"All50 fully qualified IDs unique");
const map=Object.fromEntries(B.files.map(r=>[r.path,r]));
const fp=JSON.parse(map["final11/core/controls/final11-plan.json"].complete_utf8);
const oldPlan=JSON.parse(JSON.parse(old["controller/subjects.json"]).files.find(r=>r.path==="core/controls/final11-plan.json").complete_utf8);
check(same(fp.maintenance,oldPlan.maintenance),"Whole1016 discovery subtree unchanged");
check(M.subject_selection.actual_canonical_count===1016&&fp.maintenance.test_count===1016,"Fixed1016 authentic discovery count");
check(same(M.subject_selection.ordered_ids_identity,beforeM.subject_selection.ordered_ids_identity)&&same(M.subject_selection.actual_discovery_binding_identity,beforeM.subject_selection.actual_discovery_binding_identity),"Both exact adopted discovery identities");
check(same(map["consumer19/after/package_native_evidence.py"].identity,map["final11/source-tests/references/progress-consumer.py"].identity),"Both consumers use same exact current core");
for(const p of ["binding-template.json","role-interface.json","donor.json"])check(same(map["full-continuation/package/"+p].identity,map["final11/source-tests/progress-inputs/package/"+p].identity),"Same native package input "+p);
check(same(map["full-continuation/before/binding-template.json"].identity,map["final11/source-tests/progress-inputs/before/binding-template.json"].identity),"Same exact prior native control context");
check(map["consumer19/test_continuation_consumer.py"].complete_utf8.includes("P=ROOT.parent/'full-continuation'"),"Consumer relative context preserved");
check(map["final11/source-tests/test_final11_progress_admission.py"].complete_utf8.includes("P=ROOT/'progress-inputs'"),"Final11 relative context preserved");
check(map["final11/source-tests/test_final11_fresh_scope.py"].identity.git_blob==="f047ce3fa3319d0909990275da4296c76ca8ad09","Complete fresh14 literal");
for(const phase of [M.phases[0],M.phases[2]]){const body=map[phase.source].complete_utf8;check(body.includes("mock.patch.object(subprocess,'Popen',side_effect=forbidden)")&&body.includes("mock.patch.object(socket,'socket',side_effect=forbidden)")&&body.includes("mock.patch.object(urllib.request,'urlopen',side_effect=forbidden)"),"Actual synthetic process/network rejection "+phase.name);}
check(map[M.phases[1].source].complete_utf8.includes("sys.addaudithook(prohibit_process_or_network)"),"Fresh fixture audit hook");
check(M.uses.consumer_fixture_invocations===1&&M.uses.final11_fresh_invocations===1&&M.uses.final11_progress_invocations===1,"Only three synthetic invocations");
for(const key of ["accounting_worker_invocations","canonical_test_invocations","native_invocations","original_LOG_requests","original_ZIP_requests","owner_probe_invocations","owner_fixture_invocations","real_map_reads","Git_ref_writes","Git_commit_writes","request_retries","redirects"])check(M.uses[key]===0,"No forbidden action "+key);
for(const [key,value]of Object.entries(beforeM.uses))check(M.uses[key]===value,"Prior action bound literal "+key);
check(W.includes("timeout-minutes: 20")&&W.includes("timeout-minutes: 9")&&W.includes("timeout-minutes: 4"),"Existing outer workflow budgets");
check(W.includes("persist-credentials: false")&&W.includes("fetch-depth: 1")&&W.includes("11d5960a326750d5838078e36cf38b85af677262"),"Exact minimal checkout and action pin");
check((W.match(/P196_GIT_TOKEN:/g)||[]).length===1&&W.indexOf("P196_GIT_TOKEN:")>W.indexOf("id: publish"),"Token only isolated publisher");
check(!W.slice(W.indexOf("    env:"),W.indexOf("    steps:")).includes("runner.temp"),"No invalid job-level runner context");
check((W.match(/P196_RUN_ROOT: \$\{\{ runner.temp \}\}/g)||[]).length===3,"All three step-level run roots");
for(const [key,path]of [["MANIFEST","controller/manifest.json"],["RUNNER","controller/run.py"],["PUBLISHER","controller/publish.py"]])check(W.includes("P196_"+key+"_PIN: '"+canon(rec[path].identity).trim()+"'"),"Whole workflow pin "+key);
for(const name of ["SOURCE","INPUT","AUTHORITY"])check((W.split("__ROOT_"+name+"_PIN_JSON__").length-1)===1,"Single pending Root workflow substitution "+name);
check(C.fillable_control_pointers.length===10&&same(C.fillable_control_pointers,JSON.parse(old["templates/Root-controls.json"]).fillable_control_pointers),"Ten inherited genuine control fields");
function ptr(obj,p){let cur=obj;for(const k of p.split("/").slice(1))cur=cur[k];return cur;}
for(const p of C.fillable_control_pointers){const i=p.indexOf("#"),path=p.slice(0,i),j=p.slice(i+1);check(ptr(C.templates[path],j)===null,"Unissued genuine field "+p);}
for(const [path,v]of Object.entries(C.templates)){check(same(v.manifest,rec["controller/manifest.json"].identity),"Current control manifest "+path);check(v.issuer==="Root"&&v.organizer_id===301,"Root-only template "+path);}
for(const key of ["integration_source","integration_Root_review","integration_independent_review"]){check(same(M[key],input[key]),"Exact current integration selector "+key);check(same(C.templates["control/Root-SOURCE.json"][key],input[key]),"SOURCE integration selector "+key);check(R.includes('"'+key+'"')&&P.includes('"'+key+'"'),"Both runtime approval guards "+key);}
check(M.actual.Python_fixture_results===null&&M.actual.controller===null&&M.actual.controls===null&&M.actual.publication_receipt===null&&M.actual.run===null,"All current execution fields null");
const model=(name,ok)=>{models.push({name,pass:!!ok,qualification:"Independent JS contract model only; not Python execution."});check(ok,"Qualified model "+name);};
function acceptsFixture(phase,stdout,stderr){
const matches=[...stderr.matchAll(/^(test_[A-Za-z0-9_]+) \(([^)\r\n]+)\) \.\.\. ([^\r\n]+)$/gm)];
if(!same(matches.map(m=>m[1]),phase.methods)||matches.some(m=>m[2]!=="__main__."+phase.class+"."+m[1]||m[3]!=="ok"))return false;
if(!(new RegExp("\\nRan "+phase.methods.length+" tests in [0-9.]+s\\n\\nOK\\n$")).test(stderr))return false;
if(phase.name==="final11-fresh")return stdout==="";
let v;try{v=JSON.parse(stdout);}catch(_){return false;}
const fields=["schema","synthetic_only","expected_count","actual_count","selected_tests","failures","errors","skips","expected_failures","unexpected_successes","network_calls","native_invocations","production_approval","native_acceptance","status"].sort();
const expectedSchema=phase.name==="consumer-progress"?"p196.native-continuation-consumer.synthetic-tests.v1":"p196.final11-progress-admission.synthetic-tests.v1";
return same(Object.keys(v).sort(),fields)&&v.schema===expectedSchema&&v.synthetic_only===true&&Number.isInteger(v.expected_count)&&Number.isInteger(v.actual_count)&&v.expected_count===phase.methods.length&&v.actual_count===phase.methods.length&&same(v.selected_tests,phase.methods.map(n=>"__main__."+phase.class+"."+n))&&["failures","errors","skips","expected_failures","unexpected_successes"].every(k=>Array.isArray(v[k])&&!v[k].length)&&Number.isInteger(v.network_calls)&&v.network_calls===0&&Number.isInteger(v.native_invocations)&&v.native_invocations===0&&v.production_approval===false&&v.native_acceptance===false&&v.status==="passed";
}
for(const phase of M.phases){
const err=phase.methods.map(n=>n+" (__main__."+phase.class+"."+n+") ... ok\n").join("")+"\nRan "+phase.methods.length+" tests in 0.123s\n\nOK\n";
const receipt={schema:phase.name==="consumer-progress"?"p196.native-continuation-consumer.synthetic-tests.v1":"p196.final11-progress-admission.synthetic-tests.v1",synthetic_only:true,expected_count:phase.methods.length,actual_count:phase.methods.length,selected_tests:phase.methods.map(n=>"__main__."+phase.class+"."+n),failures:[],errors:[],skips:[],expected_failures:[],unexpected_successes:[],network_calls:0,native_invocations:0,production_approval:false,native_acceptance:false,status:"passed"};
const stdout=phase.name==="final11-fresh"?"":JSON.stringify(receipt);
model(phase.name+" complete success shape",acceptsFixture(phase,stdout,err));
model(phase.name+" missing footer rejected",!acceptsFixture(phase,stdout,err.replace("\nOK\n","\n")));
model(phase.name+" skipped method rejected",!acceptsFixture(phase,stdout,err.replace("... ok","... skipped")));
model(phase.name+" wrong class rejected",!acceptsFixture(phase,stdout,err.replace("__main__.","other.")));
if(phase.name==="final11-fresh"){model("fresh nonempty stdout rejected",!acceptsFixture(phase,"unexpected",err));}
else for(const [k,v]of [["actual_count",phase.methods.length-1],["actual_count",true],["schema","wrong"],["network_calls",1],["native_invocations",1],["native_acceptance",true],["production_approval",true],["skips",["one"]],["selected_tests",[...receipt.selected_tests].reverse()]]){
model(phase.name+" rejects "+k+"="+JSON.stringify(v),!acceptsFixture(phase,JSON.stringify({...receipt,[k]:v}),err));}
}
model("Three45+5 children fit inherited480 wall",3*(45+2+3)<=480);
model("Sixteen8s requests fit inherited160s reserve",16*8<=160&&160<180);
model("Exact bundle fits2MiB without cap change",M.subjects.bytes<=2097152);
model("50 method names remain namespaced",new Set(allIDs).size===50);
return{schema:"p196.chained-progress-source-fixtures.author-checks.v1",status:"PASS_STATIC_AND_QUALIFIED_MODELS_ONLY",checks,models,totals:{checks:checks.length,models:models.length,failures:checks.filter(x=>!x.pass).length},current_fixture_execution:null,current_Python_syntax:null,current_authority:null};
};