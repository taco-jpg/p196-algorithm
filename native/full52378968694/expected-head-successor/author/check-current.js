
const Hpin=s=>H.pin(s), get=p=>load("collector-update:current:"+p), prev=p=>load("collector-update:source:record:"+p);
const {canonical,pair}=new Function("H",prev("author/whole-pair.js").text)(H);
const checks=[], check=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
const equal=(a,b)=>canonical(a)===canonical(b);
const parent="967017e7d603d287f13bd6fe2b1be6b1aba20c4b", oldParent="682d49d01b369983335b0ed353319161e884b9f0";
const branch=load("collector-update:no-dispatch:parsed").subject.branch;
const paths=["source/collect_native_zip.py","source/original-evidence-custody.yml","source/test_original_custody.py",
"templates/request.json","templates/Root-review.json","templates/control-manifest.json","rendering-contract.json","contract.json","instantiation-recipe.json","source-manifest.json"];
const pairs=paths.map(p=>pair(p,prev(p).text,get(p).text));
pairs.push(pair("derived/exact-terminal-workflow.yml",load("collector-update:old-workflow").text,get("derived/exact-terminal-workflow.yml").text));
for(const p of paths.concat(["derived/exact-terminal-workflow.yml","activation-race-proof.json"])){
 const r=get(p);check(p+" own full identity",equal(Hpin(r.text),r.identity));
}
const helper=prev("source/collect_native_zip.py").text, updated=get("source/collect_native_zip.py").text;
const expectedHelper=helper.replace('PARENT = "'+oldParent+'"','PARENT = "'+parent+'"')
 .replace('and event.get("created") is True','and event.get("created") is False\n                and event.get("before") == PARENT')
 .replace('"FIRST_PUSH_CONTEXT"','"EXPECTED_HEAD_UPDATE_CONTEXT"');
check("helper exact three replacements",updated===expectedHelper);
const regions=(s,rx)=>{const m=[...s.matchAll(rx)];return m.map((x,i)=>({name:x[2]||x[1],body:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
const beforeFunctions=regions(helper,/^( {0,4})def (\w+)\(/gm), afterFunctions=regions(updated,/^( {0,4})def (\w+)\(/gm);
check("same33 production function names",beforeFunctions.length===33&&equal(beforeFunctions.map(r=>r.name),afterFunctions.map(r=>r.name)));
for(let i=0;i<beforeFunctions.length;i++)check("production function "+beforeFunctions[i].name,beforeFunctions[i].name==="validate_inputs"?beforeFunctions[i].body!==afterFunctions[i].body:beforeFunctions[i].body===afterFunctions[i].body);
for(const p of ["source/original-evidence-custody.yml","derived/exact-terminal-workflow.yml"]){
 const old=p.startsWith("derived/")?load("collector-update:old-workflow").text:prev(p).text;
 const expected=old.replace("github.event.created == true","github.event.created == false && github.event.before == '"+parent+"'")
  .replace('assert request["control_parent"] == "'+oldParent+'"','assert request["control_parent"] == "'+parent+'"');
 const current=get(p).text;
 check(p+" exact two guarded-line changes",current===expected);
 check(p+" no stale current parent",!current.includes(oldParent));
 for(const needle of ["github.event_name == 'push'","github.event.created == false","github.event.before == '"+parent+"'",
 "github.event.deleted == false","github.event.forced == false","github.event.after == github.sha","github.run_attempt == 1",
 'assert request["control_parent"] == "'+parent+'"','request["authorization"]["current_fence"] == 28',
 'request["authorization"]["assembly_fence"] == 26','timeout --signal=TERM --kill-after=5s 45s',
 'timeout --signal=TERM --kill-after=10s 690s','timeout-minutes: 20'])check(p+" "+needle,current.includes(needle));
}
const binding=load("collector-update:binding:parsed"),tokenValues={};
for(const x of binding.workflow_correspondence.spans){
 check("terminal token same value "+x.token,tokenValues[x.token]===undefined||tokenValues[x.token]===x.inserted_utf8);
 tokenValues[x.token]=x.inserted_utf8;
}
let renderedOld=prev("source/original-evidence-custody.yml").text, renderedNew=get("source/original-evidence-custody.yml").text;
let tokenCount=0;
for(const [token,value]of Object.entries(tokenValues)){
 const c=renderedNew.split(token).length-1;tokenCount+=c;
 check("render token count "+token,c===renderedOld.split(token).length-1);
 renderedOld=renderedOld.split(token).join(value);renderedNew=renderedNew.split(token).join(value);
}
check("eight exact terminal substitutions",tokenCount===8);
check("old terminal render whole",renderedOld===load("collector-update:old-workflow").text);
check("new terminal render whole",renderedNew===get("derived/exact-terminal-workflow.yml").text);
const testOld=prev("source/test_original_custody.py").text,testNew=get("source/test_original_custody.py").text;
const originalTests=regions(testOld,/^    def (test_\w+)\(/gm), currentTests=regions(testNew,/^    def (test_\w+)\(/gm);
check("same22 test method names",originalTests.length===22&&equal(originalTests.map(r=>r.name),currentTests.map(r=>r.name)));
for(let i=0;i<originalTests.length;i++){
 const before=originalTests[i],after=currentTests[i];
 check("fixture "+before.name,before.name.startsWith("test_08")?after.body.startsWith(before.body):before.body===after.body);
}
for(const needle of ["REAL_PUBLISH_COMMIT = C.Collector.publish_commit",'def actual_activation_guard(label, **local_values):',
 'def owned_claim_race(race):','compile(C.ast.Module(body=selected, type_ignores=[]), SOURCE, "exec")',
 'with self.assertRaisesRegex(C.Stop, "^EXPECTED_HEAD_UPDATE_CONTEXT$")',
 'with self.assertRaisesRegex(C.Stop, "^ISOLATED_CONTROL_PARENT$")',
 'with self.assertRaisesRegex(C.Stop, "^SYNTHETIC_ROOT_EXPECTED_HEAD$")',
 'with self.assertRaisesRegex(C.Stop, "^REMOTE_EXPECTED_HEAD_CHANGED$")',
 'with self.assertRaisesRegex(C.Stop, "^SYNTHETIC_NONFASTFORWARD$")',
 'self.assertLess(ordered["durable_claim"], ordered["fresh_metadata"])',
 'self.assertLess(ordered["fresh_metadata"], ordered["download_original"])'])check("actual fixture seam "+needle,testNew.includes(needle));
const request=JSON.parse(get("templates/request.json").text), oldRequest=JSON.parse(prev("templates/request.json").text);
oldRequest.control_parent=parent;check("request only parent change",equal(request,oldRequest));
check("request disabled and authority unchanged/null",request.enabled===false&&equal(request.authorization,JSON.parse(prev("templates/request.json").text).authorization));
const control=JSON.parse(get("templates/control-manifest.json").text),review=JSON.parse(get("templates/Root-review.json").text);
for(const [p,key]of [["source/collect_native_zip.py","source"],["source/test_original_custody.py","tests"],["source/original-evidence-custody.yml","workflow"]])check("Root template "+key,equal(review.subject[key],get(p).identity));
for(const [p,key]of [["source/collect_native_zip.py","controls/collect_native_zip.py"],["source/test_original_custody.py","controls/test_original_custody.py"],["source/original-evidence-custody.yml",".github/workflows/original-evidence-custody.yml"]])check("control template "+key,equal(control.files[key],get(p).identity));
const contract=JSON.parse(get("contract.json").text),oldContract=JSON.parse(prev("contract.json").text),manifest=JSON.parse(get("source-manifest.json").text),recipe=JSON.parse(get("instantiation-recipe.json").text),rendering=JSON.parse(get("rendering-contract.json").text);
check("all numeric/resource bounds literal",equal(contract.bounds,oldContract.bounds));
check("ownership26/28 literal",equal(contract.current_ownership,oldContract.current_ownership)&&manifest.assembly_fence===26&&manifest.transport_fence===28);
for(const p of ["contract.json","source-manifest.json"]){
 const a=JSON.parse(get(p).text).actual;check(p+" all actual fields null",Object.values(a).every(v=>v===null));
}
for(const [k,v]of Object.entries(recipe).filter(([k])=>k.startsWith("actual_")))check("recipe null "+k,v===null);
for(const [key,p]of [["helper","source/collect_native_zip.py"],["tests","source/test_original_custody.py"],["workflow","source/original-evidence-custody.yml"],
 ["contract","contract.json"],["recipe","instantiation-recipe.json"],["rendering","rendering-contract.json"],["activation_exclusion","activation-race-proof.json"],["expected_rendered_workflow","derived/exact-terminal-workflow.yml"]])check("manifest pin "+key,equal(manifest[key],get(p).identity));
for(const [key,p]of [["source","source/collect_native_zip.py"],["tests","source/test_original_custody.py"],["workflow","source/original-evidence-custody.yml"],
 ["contract","contract.json"],["rendering","rendering-contract.json"],["activation_exclusion","activation-race-proof.json"],["expected_rendered_workflow","derived/exact-terminal-workflow.yml"]])check("recipe pin "+key,equal(recipe[key],get(p).identity));
for(const p of ["templates/request.json","templates/Root-review.json","templates/control-manifest.json"]){
 check("manifest template "+p,equal(manifest.templates[p],get(p).identity));check("recipe template "+p,equal(recipe.templates[p],get(p).identity));
}
check("render expected workflow pin",equal(rendering.expected_rendered_workflow,get("derived/exact-terminal-workflow.yml").identity));
check("render terminal tokens literal",equal(rendering.selected_terminal_token_values,tokenValues));
const input=JSON.parse(binding.input.complete_utf8);
check("unchanged exact artifact identity",equal(contract.original.artifact,input.artifact)&&equal(manifest.exact_original_artifact,input.artifact));
check("original native outcome remains failure",contract.original.run_conclusion==="failure"&&contract.original.job_conclusion==="failure");
check("all20 original step conclusions retained",contract.original.expected_steps.length===20&&equal(contract.original.expected_steps,input.expected_steps));
for(const p of ["contract.json","source-manifest.json","instantiation-recipe.json","rendering-contract.json"]){
 const a=JSON.parse(get(p).text).activation_contract;
 check(p+" same exact activation contract",equal(a,contract.activation_contract));
 check(p+" fixed shared branch/parent",a.branch===branch&&a.before===parent&&a.sole_parent===parent&&a.created===false&&a.forced===false&&a.deleted===false&&a.run_attempt===1);
}
const publication=afterFunctions.find(r=>r.name==="publish_commit").body;
check("two unchanged remote expected-head gates",publication.includes('self.remote_head(final) == parent, "REMOTE_EXPECTED_HEAD_CHANGED"')&&publication.includes('self.remote_head(final) == parent, "PREPUSH_HEAD_CHANGED"'));
check("nonforce atomic push literal",publication.includes('["push", "--porcelain", "--atomic", "origin", commit + ":refs/heads/" + BRANCH]')&&!publication.includes("--force"));
check("readback before return",publication.indexOf('"PUSH_READBACK"')<publication.indexOf("return commit"));
const main=afterFunctions.find(r=>r.name==="main").body;
const order=["collector.validate_inputs()","collector.durable_claim()","collector.fresh_metadata()","collector.download_original()"].map(s=>main.indexOf(s));
check("main exact claim before original",order.every(n=>n>=0)&&order.every((n,i)=>i===0||n>order[i-1]));
const models=[],model=(name,observed,expected)=>{models.push({name,observed,expected,pass:observed===expected});check("qualified JS model "+name,observed===expected);};
const good={created:false,deleted:false,forced:false,before:parent,after:"a".repeat(40),ref:"refs/heads/"+branch,repository:{full_name:"taco-jpg/p196-algorithm"}};
const predicate=(e,head)=>/^[0-9a-f]{40}$/.test(head)&&e.created===false&&e.before===parent&&e.deleted===false&&e.forced===false&&e.after===head&&e.ref==="refs/heads/"+branch&&e.repository?.full_name==="taco-jpg/p196-algorithm";
model("exact update",predicate(good,good.after),true);
for(const [field,value]of [["created",true],["created",0],["deleted",true],["forced",true],["before",null],["before","f".repeat(40)],["after","e".repeat(40)],["ref","refs/heads/other"],["repository",{full_name:"other/repo"}]])model(field+":"+JSON.stringify(value),predicate({...good,[field]:value},good.after),false);
const oldHead=parent,newHead="a".repeat(40),claimHead="b".repeat(40),graph={[newHead]:oldHead,[claimHead]:oldHead};
const canFF=(from,to)=>{let v=to;while(v){if(v===from)return true;v=graph[v];}return false;};
model("old claim blocks new sibling",canFF(claimHead,newHead),false);
model("new update blocks old sibling",canFF(newHead,claimHead),false);
model("sole old parent permits new control",canFF(oldHead,newHead),true);
model("sole old parent permits first claim",canFF(oldHead,claimHead),true);
const output={schema:"p196.expected-head-update.author-source-checks.v1",status:checks.some(c=>c.status==="FAIL")?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 author_task:"/root/prior_migration_review",checks,check_count:checks.length,failure_count:checks.filter(c=>c.status==="FAIL").length,
 function_regions:beforeFunctions.length,unchanged_function_regions:beforeFunctions.length-1,fixture_methods:22,unchanged_fixture_methods:21,
 qualified_JS_models:models,qualification:"These are static source checks and explicitly modeled JavaScript cases. The22 required Python fixtures, all actual controls/authority/controller/runtime/original acquisition remain unrun/null.",
 actual:{Python22:null,controller:null,authority:null,activation:null,ZIP:null,DATA:null},author_history:load("collector-update:author-history")};
const correspondence={schema:"p196.expected-head-update.complete-correspondence.v1",status:"SOURCE_ONLY",pairs,
 pair_count:pairs.length,qualification:"All whole before/after bodies and sequential UTF8 forward/inverse spans are complete. The terminal workflow pair is a derived exact source body, not a constructed new controller."};
for(const [p,obj]of [["author/checks.json",output],["correspondence.json",correspondence]]){
 const text=canonical(obj);store("collector-update:current:"+p,{identity:Hpin(text),text});
}
return {checks:checks.length,failures:checks.filter(c=>c.status==="FAIL"),pairs:pairs.length,models:models.length,check_pin:Hpin(canonical(output)),correspondence_pin:Hpin(canonical(correspondence))};
