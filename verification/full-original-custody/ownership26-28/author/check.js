return function check(base,built,H,C){
 const checks=[],ok=(name,value,detail=null)=>{checks.push({name,pass:!!value,detail});if(!value)throw Error("Fence binding check "+name);};
 const old=Object.fromEntries(base.records.map(r=>[r.path,r])),neo=Object.fromEntries(built.records.map(r=>[r.path,r]));
 const samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]),j=(m,p)=>JSON.parse(m[p].complete_utf8);
 ok("exact-nine-changed-paths",C(built.pairs.map(p=>p.path).sort())===C(["source/collect_native_zip.py","source/original-evidence-custody.yml","templates/request.json","templates/Root-review.json","templates/control-manifest.json","rendering-contract.json","contract.json","instantiation-recipe.json","source-manifest.json"].sort()));
 for(const r of built.records)ok("whole-current-identity:"+r.path,samePin(H.pin(r.complete_utf8),r.identity));
 for(const p of built.pairs){
   ok("whole-predecessor:"+p.path,p.before.complete_utf8===old[p.path].complete_utf8&&samePin(p.before.identity,old[p.path].identity));
   ok("whole-successor:"+p.path,p.after.complete_utf8===neo[p.path].complete_utf8&&samePin(p.after.identity,neo[p.path].identity));
   for(const [direction,from,to]of[["forward",p.before.complete_utf8,p.after.complete_utf8],["inverse",p.after.complete_utf8,p.before.complete_utf8]]){let s=from;for(const z of p[direction].spans.slice().sort((a,b)=>b.before_offset_utf8-a.before_offset_utf8)){ok(direction+"-preimage:"+p.path+":"+z.before_offset_utf8,s.slice(z.before_offset_utf8,z.before_offset_utf8+z.removed_bytes)===z.removed_utf8);s=s.slice(0,z.before_offset_utf8)+z.inserted_utf8+s.slice(z.before_offset_utf8+z.removed_bytes);}ok(direction+"-whole:"+p.path,s===to);}
 }
 const hp="source/collect_native_zip.py",wp="source/original-evidence-custody.yml",tp="source/test_original_custody.py";
 ok("helper-exact-one-constant",neo[hp].complete_utf8.replace('CURRENT_EXECUTOR, CURRENT_FENCE = "301", 28','CURRENT_EXECUTOR, CURRENT_FENCE = "301", 27')===old[hp].complete_utf8);
 ok("workflow-exact-two-assertions",neo[wp].complete_utf8.replace('assert request["authorization"]["current_fence"] == 28','assert request["authorization"]["current_fence"] == 27').replace('assert request["authorization"]["assembly_fence"] == 26','assert request["authorization"]["assembly_fence"] == 25')===old[wp].complete_utf8);
 ok("complete-tests-identical",neo[tp].complete_utf8===old[tp].complete_utf8);
 const methods=[...neo[tp].complete_utf8.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);ok("exact22-test-methods",methods.length===22,methods);
 const req=j(neo,"templates/request.json"),oldreq=j(old,"templates/request.json");const reverted=JSON.parse(JSON.stringify(req));reverted.authorization.assembly_fence=25;reverted.authorization.current_fence=27;ok("request-only-current-fences",C(reverted)===C(oldreq));
 ok("request-inactive",req.enabled===false&&req.branch===null&&req.authorization.reference===null&&req.independent_source_review===null);
 for(const path of["templates/input.json","templates/opaque-original-backup.json","full-role-expectations.json"])ok("unchanged-current-input:"+path,neo[path].complete_utf8===old[path].complete_utf8);
 const ren=j(neo,"rendering-contract.json"),oldren=j(old,"rendering-contract.json");ok("all-eight-render-occurrences-retained",ren.total_exact_substitutions===8&&C(ren.tokens)===C(oldren.tokens)&&ren.tokens.every(t=>neo[wp].complete_utf8.split(t.token).length-1===t.occurrences));
 ok("rendering-current-workflow",samePin(ren.fixed_workflow,built.current.workflow));ok("rendering-current-helper",samePin(ren.helper_unchanged,built.current.helper));
 const recipe=j(neo,"instantiation-recipe.json"),oldrecipe=j(old,"instantiation-recipe.json");for(const k of["known_producer","profile","unchanged_bounds","pending_terminal_fields","prior_evidence","required_original_scope","required_parent","exact_control_files","tree_requirement"])ok("recipe-invariant:"+k,C(recipe[k])===C(oldrecipe[k]));
 for(const [k,p]of[["source","helper"],["workflow","workflow"],["rendering","rendering"],["contract","contract"]])ok("recipe-current:"+k,samePin(recipe[k],built.current[p]));
 for(const [path,pin]of Object.entries(recipe.templates))ok("recipe-template:"+path,samePin(pin,neo[path]?.identity??old[path].identity));
 const man=j(neo,"source-manifest.json"),oldman=j(old,"source-manifest.json");for(const k of["limits","fixed_producer","full_source_context","exact_original_artifact","required_parent","required_branch","tests","selected_kind","status","actual"])ok("manifest-invariant:"+k,C(man[k])===C(oldman[k]));
 for(const [k,p]of[["helper","helper"],["workflow","workflow"],["rendering","rendering"],["contract","contract"],["recipe","recipe"]])ok("manifest-current:"+k,samePin(man[k],built.current[p]));
 for(const [path,pin]of Object.entries(man.templates))ok("manifest-template:"+path,samePin(pin,neo[path]?.identity??old[path].identity));
 const root=j(neo,"templates/Root-review.json"),cm=j(neo,"templates/control-manifest.json");ok("root-review-still-unissued",root.status===null&&root.actual_source_read===null&&root.evidence===null&&root.reviewer_task===null&&root.subject.input===null);
 ok("six-leaf-manifest-still-inert",cm.activation===null&&cm.files["controls/request.json"]===null&&cm.files["controls/independent-source-review.json"]===null);
 ok("same-current-owner",C(built.ownership)===C({assembly_fence:26,executor:"301",transport_fence:28}));
 return {schema:"p196.full-original-custody.fence26-28.author-checks.v1",status:"PASS_FINITE_SOURCE_ONLY",checks,passing:checks.length,failures:0,changed_paths:built.pairs.length,forward_spans:built.pairs.reduce((n,p)=>n+p.forward.spans.length,0),inverse_spans:built.pairs.reduce((n,p)=>n+p.inverse.spans.length,0),Python_executions:0,original_acquisitions:0,actual_controller:null,actual_authority:null};
};