return function(H,old,B,refs){
const C=[],M=[],ok=(name,v)=>C.push({name,pass:!!v}),sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
const pin=(a,b)=>["bytes","git_blob","sha256"].every(k=>a?.[k]===b?.[k]);
const bytesame=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
function join(parts){const r=new Uint8Array(parts.reduce((n,p)=>n+p.length,0));let at=0;for(const p of parts){r.set(p,at);at+=p.length;}return r;}
function apply(text,steps,label){let a=H.utf8(text);for(let i=0;i<steps.length;i++){const s=steps[i],before=H.utf8(s.old_text),after=H.utf8(s.new_text);ok(label+"/"+i+"/offset",Number.isSafeInteger(s.at)&&s.at>=0&&s.at+before.length<=a.length);ok(label+"/"+i+"/preimage",bytesame(a.slice(s.at,s.at+before.length),before));a=join([a.slice(0,s.at),after,a.slice(s.at+before.length)]);}return a;}
const r=B.records,J=p=>JSON.parse(r[p].text),O=p=>JSON.parse(old[p].text);
ok("thirteen-whole-pairs",B.pairs.length===13);
ok("twenty-six-spans-each-way",B.pairs.reduce((n,p)=>n+p.forward.length,0)===26&&B.pairs.reduce((n,p)=>n+p.inverse.length,0)===26);
for(const p of B.pairs){ok("pair/"+p.path+"/old",p.before.complete_utf8===old[p.path].text&&pin(p.before.identity,old[p.path].identity));ok("pair/"+p.path+"/new",p.after.complete_utf8===r[p.path].text&&pin(p.after.identity,r[p.path].identity));ok("pair/"+p.path+"/old-whole",pin(H.pin(p.before.complete_utf8),p.before.identity));ok("pair/"+p.path+"/new-whole",pin(H.pin(p.after.complete_utf8),p.after.identity));ok("pair/"+p.path+"/forward",bytesame(apply(p.before.complete_utf8,p.forward,p.path+"/forward"),H.utf8(p.after.complete_utf8)));ok("pair/"+p.path+"/inverse",bytesame(apply(p.after.complete_utf8,p.inverse,p.path+"/inverse"),H.utf8(p.before.complete_utf8)));}
const parent="df915165d96cb9f0f39d7d705868be5cacb805ff",prev="682d49d01b369983335b0ed353319161e884b9f0";
const helper=r["source/collect_native_zip.py"].text,ht=old["source/collect_native_zip.py"].text;
ok("helper-only-one-parent-literal",ht.replace('PARENT = "'+prev+'"','PARENT = "'+parent+'"')===helper);
const defs=s=>[...s.matchAll(/^([ ]*)def ([A-Za-z_]\w*)\(/gm)].map(m=>({offset:m.index,indent:m[1],name:m[2]}));
const hd=defs(helper),od=defs(ht);ok("all33-helper-declarations",hd.length===33&&eq(hd.map(d=>[d.indent,d.name]),od.map(d=>[d.indent,d.name])));
ok("all-helper-function-and-class-region-bytes-literal",helper.slice(helper.indexOf("def require("))===ht.slice(ht.indexOf("def require(")));
for(let i=0;i<hd.length;i++){const end=hd[i+1]?.offset??helper.length,oldend=od[i+1]?.offset??ht.length;ok("helper-region/"+hd[i].name,helper.slice(hd[i].offset,end)===ht.slice(od[i].offset,oldend));}
const nt=r["source/test_original_custody.py"].text,ot=old["source/test_original_custody.py"].text;
ok("tests-only-one-authorized-parent-literal",ot.replace('self.assertEqual(C.PARENT, "'+prev+'")','self.assertEqual(C.PARENT, "'+parent+'")')===nt);
const methods=s=>[...s.matchAll(/^    def (test_[^(]+)\(/gm)].map(m=>({name:m[1],offset:m.index}));
const nm=methods(nt),om=methods(ot);ok("22-names-and-order-literal",nm.length===22&&eq(nm.map(x=>x.name),om.map(x=>x.name)));
for(let i=0;i<nm.length;i++){const end=nm[i+1]?.offset??nt.indexOf("\ndef main()"),oldend=om[i+1]?.offset??ot.indexOf("\ndef main()");let b=ot.slice(om[i].offset,oldend),a=nt.slice(nm[i].offset,end);if(nm[i].name==="test_08_exact_repository_original_and_publication_scope")b=b.replace(prev,parent);ok("fixture-whole-method/"+nm[i].name,a===b);}
ok("fixture-runtime-result-gate-literal",nt.slice(nt.indexOf("def main():"))===ot.slice(ot.indexOf("def main():")));
const expectedRole="current-native-producer-root-source",badRole="current-native-producer-Root-source";
const input=J("templates/input.json"),req=J("templates/request.json");
ok("input-exact-one-role-case-change",old["templates/input.json"].text.replace(badRole,expectedRole)===r["templates/input.json"].text);
ok("request-only-parent-and-role",old["templates/request.json"].text.replace(prev,parent).replace(badRole,expectedRole)===r["templates/request.json"].text);
ok("all-three-prior-identities-literal",input.prior_evidence.length===3&&input.prior_evidence.every((e,i)=>pin(e,O("templates/input.json").prior_evidence[i])));
ok("current-role-lowercase",input.prior_evidence[2].role===expectedRole);
ok("literal-regex-retained",helper.includes('re.fullmatch("[a-z][a-z0-9_-]{0,79}", descriptor["role"])'));
ok("request-input-joins",eq(req.input,input));
ok("request-disabled-unbound",req.enabled===false&&req.authorization.reference===null&&req.independent_source_review===null);
ok("opaque-unbound",input.opaque_original_backup.enabled===false&&input.opaque_original_backup.root_authorization_reference===null);
ok("original-budget-object-literal",eq(req.authorization,O("templates/request.json").authorization));
ok("all-target-values-identical",eq({...input,prior_evidence:O("templates/input.json").prior_evidence},O("templates/input.json")));
const manifest=J("source-manifest.json"),recipe=J("instantiation-recipe.json"),contract=J("contract.json"),render=J("rendering-contract.json"),cm=J("templates/control-manifest.json"),review=J("templates/Root-review.json"),race=J("activation-race-proof.json");
const sp={"source":"source/collect_native_zip.py","tests":"source/test_original_custody.py","workflow":"derived/exact-terminal-workflow.yml"};
for(const[k,p]of Object.entries(sp))ok("Root-review-selected/"+k,pin(review.subject[k],r[p].identity));
ok("Root-review-null-current-slots",review.status===null&&review.actual_source_read===null&&review.evidence===null&&review.reviewer_task===null&&review.subject.input===null);
const manifestPaths={".github/workflows/original-evidence-custody.yml":"derived/exact-terminal-workflow.yml","controls/collect_native_zip.py":"source/collect_native_zip.py","controls/test_original_custody.py":"source/test_original_custody.py"};
for(const[k,p]of Object.entries(manifestPaths))ok("control-manifest/"+k,pin(cm.files[k],r[p].identity));
ok("control-manifest-current-null",cm.activation===null&&cm.files["controls/request.json"]===null&&cm.files["controls/independent-source-review.json"]===null&&Object.keys(cm.files).length===5);
for(const obj of [manifest,recipe]){const n=obj===manifest?"manifest":"recipe";ok(n+"/parent",obj.required_parent===parent);for(const[p,x]of Object.entries(obj.templates))ok(n+"/template/"+p,pin(x,(r[p]||old[p]).identity));ok(n+"/rendering",pin(obj.rendering,r["rendering-contract.json"].identity));ok(n+"/contract",pin(obj.contract,r["contract.json"].identity));ok(n+"/terminal-workflow",pin(obj.expected_rendered_workflow,r["derived/exact-terminal-workflow.yml"].identity));ok(n+"/current-failure",eq(obj.closed_failed_attempt,B.closed_failed_attempt));ok(n+"/current-actual-nulls",Object.values(obj.actual).every(x=>x===null));}
ok("manifest-recipe",pin(manifest.recipe,r["instantiation-recipe.json"].identity));
ok("manifest-helper",pin(manifest.helper,r["source/collect_native_zip.py"].identity));
ok("manifest-tests",pin(manifest.tests,r["source/test_original_custody.py"].identity));
ok("manifest-workflow",pin(manifest.workflow,r["source/original-evidence-custody.yml"].identity));
ok("recipe-helper",pin(recipe.source,r["source/collect_native_zip.py"].identity));
ok("recipe-tests",pin(recipe.tests,r["source/test_original_custody.py"].identity));
ok("recipe-workflow",pin(recipe.workflow,r["source/original-evidence-custody.yml"].identity));
for(const[k,p]of Object.entries({helper:"source/collect_native_zip.py",tests:"source/test_original_custody.py",workflow:"source/original-evidence-custody.yml"}))ok("contract-source/"+k,pin(contract.sources[k],r[p].identity));
ok("contract-bounds-literal",eq(contract.bounds,O("contract.json").bounds));
ok("request-limits-literal",eq(req.limits,O("templates/request.json").limits));
ok("recipe-bounds-literal",eq(recipe.unchanged_bounds,O("instantiation-recipe.json").unchanged_bounds));
ok("manifest-limits-literal",eq(manifest.limits,O("source-manifest.json").limits));
ok("ownership-descriptor-literal",eq(contract.current_ownership,O("contract.json").current_ownership));
for(const obj of [contract,recipe,render])ok("same-current-activation/"+(obj===contract?"contract":obj===recipe?"recipe":"render"),eq(obj.activation_contract,B.activation));
ok("no-reseed-no-new-branch",B.activation.reseed===false&&B.activation.new_branch===false&&B.activation.delete===false&&B.activation.force===false&&B.activation.automatic_retry===false);
ok("same-branch",B.activation.branch===O("instantiation-recipe.json").proposed_exact_branch);
ok("required-existing-head",race.required_seed===null&&race.required_existing_head===parent&&race.new_controller_sole_parent===parent);
ok("native-consumption-scope",eq(B.closed_failed_attempt.cumulative_native_consumption,{ZIP:1,LOG:1})&&eq(B.closed_failed_attempt.native_requests,{ZIP:0,LOG:0,metadata:0})&&B.closed_failed_attempt.unused_supplemental_native_ZIP_allowance===1&&B.closed_failed_attempt.new_Root_grant_required===true);
ok("failure-pins",pin(B.closed_failed_attempt.Root_failure,refs.failure)&&pin(B.closed_failed_attempt.independent_failure,refs.failure_review)&&pin(B.closed_failed_attempt.closed_grant,refs.closed_grant));
ok("render-eight-steps",render.total_exact_substitutions===8&&render.complete_sequential_forward.length===8&&render.complete_sequential_inverse.length===8);
ok("current-terminal-forward",bytesame(apply(r["source/original-evidence-custody.yml"].text,render.complete_sequential_forward,"terminal-forward"),H.utf8(r["derived/exact-terminal-workflow.yml"].text)));
ok("current-terminal-inverse",bytesame(apply(r["derived/exact-terminal-workflow.yml"].text,render.complete_sequential_inverse,"terminal-inverse"),H.utf8(r["source/original-evidence-custody.yml"].text)));
for(const p of ["source/original-evidence-custody.yml","derived/exact-terminal-workflow.yml"]){const f=r[p].text,oldf=old[p].text;
 ok(p+"/unchanged-fixture-capture-tail",f.slice(f.indexOf("      - name: Check synthetic custody regressions"))===oldf.slice(oldf.indexOf("      - name: Check synthetic custody regressions")));
 ok(p+"/real-bind-before22",f.indexOf("preflight.bind_input(request)")>f.indexOf("assert actual == pin")&&f.indexOf("preflight.bind_input(request)")<f.indexOf("      - name: Check synthetic custody regressions"));
 ok(p+"/isolated-no-bytecode",f.includes("python3 -I -B - <<'PY'"));
 ok(p+"/actual-input-identities",f.includes('assert preflight.INPUT == subject')&&f.includes('assert preflight.identity(preflight.encode(preflight.INPUT)) == review["subject"]["input"]'));
 ok(p+"/pure-module-load",f.includes('spec_from_file_location("p196_custody_input_preflight", base / "controls/collect_native_zip.py")')&&f.includes("spec.loader.exec_module(preflight)"));
 ok(p+"/no-Collector-preflight",!f.slice(f.indexOf("          # Validate the real"),f.indexOf("      - name: Check synthetic custody")).includes("Collector("));
 ok(p+"/parent-event",f.includes("github.event.before == '"+parent+"'")&&f.includes('request["control_parent"] == "'+parent+'"')&&f.includes('preflight.PARENT == request["control_parent"]'));
 ok(p+"/no-stale-operative-parent",!f.includes(prev));
 ok(p+"/role-case",f.includes(expectedRole)&&!f.includes(badRole));
}
const first=helper.indexOf("def bind_input("),last=helper.indexOf("\ndef stable("),bindBody=helper.slice(first,last);
ok("bind-input-pure-guard-route",!/\b(open_once|download_original|fresh_metadata|publish_commit|Collector|subprocess\.|urlopen)\(/.test(bindBody));
const wf=r["derived/exact-terminal-workflow.yml"].text;
const pyLiteral=[...wf.matchAll(/json\.loads\(("(?:[^"\\]|\\.)*")\)/g)].map(m=>JSON.parse(JSON.parse(m[1])));
ok("workflow-complete-corrected-prior-assertion",pyLiteral.some(x=>eq(x,input.prior_evidence)));
ok("workflow-exact-original-artifact",pyLiteral.some(x=>eq(x,input.artifact)));
ok("workflow-exact-original21outcomes",pyLiteral.some(x=>eq(x,input.expected_steps)));
ok("full-source-failure-retained",input.run_conclusion==="failure"&&input.job_conclusion==="failure"&&input.expected_steps[11].conclusion==="failure"&&input.expected_steps[12].conclusion==="skipped"&&input.expected_steps[13].conclusion==="skipped");
function priorGate(d){return d&&typeof d==="object"&&!Array.isArray(d)&&eq(Object.keys(d).sort(),["bytes","git_blob","role","sha256"])&&typeof d.role==="string"&&/^[a-z][a-z0-9_-]{0,79}$/.test(d.role)&&Number.isInteger(d.bytes)&&d.bytes>0&&d.bytes<=2097152&&typeof d.sha256==="string"&&/^[0-9a-f]{64}$/.test(d.sha256)&&typeof d.git_blob==="string"&&/^[0-9a-f]{40}$/.test(d.git_blob);}
const sample=input.prior_evidence[2];
const cases=[["corrected-complete-prior",sample,true],["actual-failed-uppercase",{...sample,role:badRole},false],["empty-role",{...sample,role:""},false],["uppercase-leading",{...sample,role:"Root"},false],["role81",{...sample,role:"r".repeat(81)},false],["role80",{...sample,role:"r".repeat(80)},true],["bytes-null",{...sample,bytes:null},false],["bytes-bool",{...sample,bytes:true},false],["bytes-zero",{...sample,bytes:0},false],["bytes-limit",{...sample,bytes:2097152},true],["bytes-over",{...sample,bytes:2097153},false],["bytes-fraction",{...sample,bytes:1.5},false],["sha63",{...sample,sha256:"a".repeat(63)},false],["git39",{...sample,git_blob:"a".repeat(39)},false]];
for(const[name,value,want]of cases){const got=!!priorGate(value);M.push({name,expected:want,observed:got,pass:got===want});}
ok("all-three-current-priors-pass-exact-model",input.prior_evidence.every(priorGate));
return{schema:"p196.supplemental-preclaim-repair.author-source-checks.v1",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,qualified_JS_prior_gate_models:M,models_passed:M.filter(x=>x.pass).length,models_failed:M.filter(x=>!x.pass).length,model_qualification:"These are finite JS models of the unchanged INPUT_PRIOR_IDENTITY predicate only, not actual Python, a full bind_input runtime execution, authority or original acquisition.",counts:{whole_pairs:13,forward_spans:26,inverse_spans:26,helper_definitions:33,literal_helper_regions:33,fixture_methods:22,literal_other_fixture_methods:21,changed_fixture_literals:1,terminal_substitutions:8},actual_Python:null,actual_bind_input:null,actual_fixture22:null,authority:null,controller:null,original_acquisition:null,native_acceptance:false};
};