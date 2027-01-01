return function reviewFFBAPackage(H, sourceRaw, rawByRole, mode) {
"use strict";
if(mode===undefined)mode="all";
if(!["all","carry"].includes(mode))throw Error("Exact source review mode");
const checks=[],need=(v,id)=>{checks.push({id,pass:v===true});if(v!==true)throw Error(id);};
const canonical=v=>{if(v===null)return"null";if(typeof v==="string"||typeof v==="boolean")return JSON.stringify(v);if(typeof v==="number"){if(!Number.isFinite(v))throw Error("finite comparison number");return JSON.stringify(v);}if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";if(!v||typeof v!=="object")throw Error("JSON comparison domain");return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";};
const eq=(a,b)=>canonical(a)===canonical(b),safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!=="..");
const S=JSON.parse(sourceRaw),raw={};
need(S.schema==="p196.fixed99-FFBA-adapter.SOURCE.v1"&&S.status==="SOURCE_ONLY_UNEXECUTED","source schema and scope");
need(S.current_target===null&&S.current_runtime===null&&S.execution_authority===null&&S.current_origin_profile===null,"all future target runtime authority and origin slots null");
need(S.original_endpoint_requests===0&&eq(S.ref_updates,[]),"no original requests or ref changes");
need(Array.isArray(S.records)&&new Set(S.records.map(x=>x.role)).size===S.records.length,"unique exact record roles");
for(const r of S.records){
 let body=typeof r.complete_utf8==="string"?r.complete_utf8:rawByRole[r.role];
 if(body===undefined&&mode==="carry"&&r.phase==="data"){need(r.role==="original-pack","only whole original pack can be carried");continue;}
 need(typeof body==="string","whole record present:"+r.role);
 need(eq(H.pin(body),r.identity),"whole record identity:"+r.role);
 raw[r.role]=body;
}
const o=r=>JSON.parse(raw[r]),pin=r=>H.pin(raw[r]);
const methods=body=>Array.from(body.matchAll(/^    def (test[0-9]+_[A-Za-z0-9_]+)\(self\):/gm),m=>m[1]);
const assignment=(body,name)=>{const line=body.split("\n").find(x=>x.startsWith(name+" = "));if(!line)throw Error("missing assignment:"+name);return JSON.parse(line.slice(name.length+3));};
const prior=o("prior-Guard-SOURCE");
for(const [oldRole,currentRole]of [["current-helper","prior-helper"],["current-table","old-Guard-table"],["new-tests","old-Guard-tests"],["old66-tests","old66-tests"],["old40-tests","old40-tests"],["dispatcher","dispatcher"],["old-original-helper","old-original-helper"],["old-original-table","old-original-table"],["old-interval-table","old-interval-table"],["prior51-table","old51-table"],["test-map","prior-test-map"],["case-runner","prior-case-runner"]]){
 need(eq(prior.records.find(x=>x.role===oldRole).identity,pin(currentRole)),"frozen Guard record literal:"+oldRole);
}
need(raw.hook.startsWith(raw["prior-helper"])&&H.pin(raw.hook.slice(raw["prior-helper"].length)).bytes===515,"whole Guard prefix and exact515 suffix");
need(raw.hook.slice(raw["prior-helper"].length).includes("return _fixed99_guard_inspect(name, value, rows, root=root, validator_role=validator_role)"),"literal prior delegate");
need(raw.hook.slice(raw["prior-helper"].length).includes("if observed is not None:\n        return observed"),"new exact role result precedes delegation");
const corr=o("correspondence");
need(corr.schema==="p196.fixed99.FFBA.exact-source-correspondence.v1"&&corr.pairs.length===5,"five whole pairs");
let spans=0;
for(const p of corr.pairs){
 const before=raw[p.before_role],after=raw[p.after_role];
 need(typeof before==="string"&&typeof after==="string"&&eq(H.pin(before),p.before)&&eq(H.pin(after),p.after),"pair whole inputs:"+p.name);
 let f=before,i=after,previousBefore=before.length+1,previousAfter=after.length+1;
 for(const s of [...p.spans].reverse()){
  need(Number.isSafeInteger(s.before_offset_utf16)&&s.before_offset_utf16>=0&&Number.isSafeInteger(s.after_offset_utf16)&&s.after_offset_utf16>=0,"typed offsets:"+p.name+":"+spans);
  need(typeof s.before==="string"&&typeof s.after==="string"&&s.before_offset_utf16+s.before.length<=previousBefore&&s.after_offset_utf16+s.after.length<=previousAfter,"disjoint complete regions:"+p.name+":"+spans);
  need(f.slice(s.before_offset_utf16,s.before_offset_utf16+s.before.length)===s.before&&i.slice(s.after_offset_utf16,s.after_offset_utf16+s.after.length)===s.after,"exact region bytes:"+p.name+":"+spans);
  f=f.slice(0,s.before_offset_utf16)+s.after+f.slice(s.before_offset_utf16+s.before.length);
  i=i.slice(0,s.after_offset_utf16)+s.before+i.slice(s.after_offset_utf16+s.after.length);
  previousBefore=s.before_offset_utf16;previousAfter=s.after_offset_utf16;spans++;
 }
 need(f===after&&i===before,"whole forward inverse:"+p.name);
}
need(spans===32&&corr.pairs.find(x=>x.name==="case-runner").spans.length===18,"exact32 changed spans including18 runner spans");
const helper=raw.helper,tests=raw.tests,table=o("table"),routes=o("route-map"),index=o("fixture-index"),map=o("test-map"),oldMap=o("prior-test-map"),runner=raw["case-runner"],oldRunner=raw["prior-case-runner"],runtime=o("runtime-proposal"),oldRuntime=o("prior-runtime-proposal");
need(eq(assignment(helper,"DATA_PIN"),pin("table"))&&eq(assignment(helper,"DEPENDENCY_PIN"),pin("old-original-helper")),"literal sidecar and unchanged reader pins");
for(const [name,value]of [["MAX_BODY",1270677],["MAX_TABLE",540582],["MAX_NODES",200000],["MAX_DEPTH",64]]){
 need(helper.includes(name+" = "+value+"\n"),"unchanged finite helper bound:"+name);
}
need(H.pin(raw.table).bytes<=540582&&Object.keys(table).length===16,"bounded exact sixteen-row sidecar");
need(helper.includes('return type(value) is int and minimum <= value <= maximum'),"strict integer helper");
need(helper.includes('sort_keys=True, separators=(",", ":"), allow_nan=False'),"typed deterministic JSON comparator");
need(helper.includes('object_pairs_hook=pairs, parse_constant=reject'),"duplicate-key and nonfinite refusal");
need(helper.includes('selected_role = type(original_role) is str and original_role in ROLE_BODIES'),"unhashable original role safely refused");
need(helper.includes('B.need(equal(parsed, value), "Typed parsed JSON differs from the complete original bytes")'),"whole raw to parsed-value join");
need(helper.includes('B.need(name == binding["canonical_path"], "Exact current canonical owner path required")'),"exact current path join");
need(helper.includes('metadata = verify_metadata(parsed, binding)\n        rows.append('),"all semantic checks before one appended receipt");
need(!/^\s*(?:from|import)\s+(?:subprocess|urllib|requests|socket|importlib)\b/m.test(helper),"no process network or archived-code imports");
for(const s of ['"native_invocations": 0','"current_official_replay_credit": 0','"native_acceptance": False','"runtime_authority_granted": False','"external_payloads_rehashed": False','"source_or_object_execution": False']){
 need(helper.includes(s),"explicit historical-only boundary:"+s);
}
const declaredRoles=JSON.parse(helper.slice(helper.indexOf("ROLE_BODIES = ")+14,helper.indexOf("\nSCHEMAS =")));
const measuredRoles={};const selected={};let primary=0,fieldCount=0;
const routeByBlob=new Map(routes.records.map(r=>[r.identity.git_blob,r]));
for(const[blob,row]of Object.entries(table)){
 const route=routeByBlob.get(blob);
 need(route&&eq(row.identity,route.identity)&&row.canonical_path===route.current_path&&eq(row.original_roles,route.original_paths),"whole route/body/roles:"+blob);
 need(row.schema===route.schema&&row.historical_only===true&&safe(row.canonical_path),"historical safe path:"+blob);
 need(row.identity.git_blob===blob&&Number.isSafeInteger(row.identity.bytes)&&row.identity.bytes<=1270677,"typed bounded body:"+blob);
 need(Array.isArray(row.top_level_keys)&&eq(Object.keys(row.field_identities).sort(),row.top_level_keys),"complete top-field projection:"+blob);
 need(row.primary_sources.length===row.counts.sources,"complete primary source domain:"+blob);
 for(const role of row.original_roles)(measuredRoles[role]??=[]).push(blob);
 selected[blob]={identity:row.identity,canonical_path:row.canonical_path,original_roles:row.original_roles,schema:row.schema};
 primary+=row.counts.sources;fieldCount+=row.top_level_keys.length;
}
need(eq(declaredRoles,measuredRoles)&&Object.keys(declaredRoles).length===16&&Object.values(declaredRoles).reduce((n,x)=>n+x.length,0)===17,"all16 roles17 whole versions");
need(primary===40&&fieldCount===915,"exact40 source rows and915 complete fields");
need(eq(H.pin(canonical(selected)),assignment(helper,"SELECTION_PIN")),"complete selection pin");
const oldRoles=new Set();
for(const role of ["old-original-table","old-interval-table","old51-table","old-Guard-table"])for(const row of Object.values(o(role)))for(const p of row.original_roles)oldRoles.add(p);
need(oldRoles.size===90&&Object.keys(declaredRoles).every(r=>!oldRoles.has(r)),"ninety old roles disjoint and delegated");
need(eq(index.table,pin("table"))&&index.files.length===16,"whole fixture index table and domain");
for(const row of index.files){need(row.file===row.identity.git_blob+".json"&&eq(row.identity,table[row.identity.git_blob].identity),"fixture whole pin:"+row.file);}
const testSpecs=[["old66-tests",66,"test_audit_fixed_interval_manifests","FixedIntervalManifestTests"],["old40-tests",40,"test_audit_fixed51_manifests","Fixed51ManifestTests"],["old-Guard-tests",40,"test_audit_fixed99_manifests","Fixed99ManifestTests"],["tests",40,"test_audit_fixed99_ffba_manifests","Fixed99FFBAManifestTests"]];
let allIds=[];for(const[role,count,module,cls]of testSpecs){const names=methods(raw[role]);need(names.length===count&&new Set(names).size===count,"whole method domain:"+role);need(names.every((n,i)=>n.startsWith("test"+String(i+1).padStart(2,"0")+"_")),"exact ordered case numbers:"+role);allIds.push(...names.map(n=>module+"."+cls+"."+n));}
need(eq(assignment(tests,"FIXTURE_PIN"),pin("fixture-index"))&&eq(assignment(tests,"GUARD_BEFORE"),pin("prior-helper"))&&eq(assignment(tests,"GUARD_AFTER"),pin("hook"))&&eq(assignment(tests,"DISPATCHER_PIN"),pin("dispatcher")),"new test whole source pins");
need(tests.includes('compile(ast.parse(dispatcher.decode("utf-8"))')&&tests.includes('self.assertEqual(total, 146)')&&tests.includes('self.assertTrue(callable(G.inspect) and callable(G._fixed99_guard_inspect))'),"new parse and full prior-source preservation cases");
need(tests.includes('self.assertEqual(raw.count(b"_fixed99_guard_inspect = inspect"), 1)')&&tests.includes('self.assertEqual(len(suffix), 515)'),"exact appended hook inverse fixture");
need(!/@unittest\.(skip|expectedFailure)/.test(tests)&&!tests.includes("skipTest("),"no skipped or expected-failure new cases");
need(tests.includes("result.testsRun == 40 and not result.skipped")&&tests.includes("not result.expectedFailures and not result.unexpectedSuccesses"),"exact actual40 outcome gate");
need(eq(assignment(runner,"EXPECTED_IDS"),allIds)&&eq(assignment(runner,"EXPECTED_IDS").slice(0,146),assignment(oldRunner,"EXPECTED_IDS")),"literal first146 identities plus40");
need(eq(assignment(runner,"EXPECTED_MAP_PIN"),pin("test-map")),"whole map pinned by runner");
const groups=assignment(runner,"GROUPS"),oldGroups=assignment(oldRunner,"GROUPS"),paths=assignment(runner,"CI_PATHS"),oldPaths=assignment(oldRunner,"CI_PATHS");
need(groups.length===4&&eq(groups.slice(0,3),oldGroups)&&eq(groups.map(g=>g.count),[66,40,40,40]),"literal three prior groups and exact fourth");
for(const[p,v]of Object.entries(oldPaths))need(paths[p]===v,"literal prior fixture location:"+p);
need(Object.keys(paths).length===52&&new Set(Object.values(paths)).size===52,"exact52 unique CI fixture locations");
need(runner.slice(runner.indexOf("def need("),runner.indexOf('need(len(sys.argv)'))===oldRunner.slice(oldRunner.indexOf("def need("),oldRunner.indexOf('need(len(sys.argv)')),"all runner functions and recorded result class literal");
need(runner.includes("MAX_INPUT = 1048576\nMAX_REPORT = 4194304")&&eq(assignment(runner,"OLD_FIXTURE_PIN"),assignment(oldRunner,"OLD_FIXTURE_PIN")),"unchanged runner bounds and old reconstructed fixture");
need(map.files.length===66&&map.file_count===66&&map.total_bytes===14416093&&map.required_total_cases===186&&map.unchanged_old_case_count===146,"exact map accounting");
need(new Set(map.files.map(r=>r.path)).size===66&&map.files.reduce((n,r)=>n+r.identity.bytes,0)===14416093,"unique complete mapped inputs");
const byPath=new Map(map.files.map(r=>[r.path,r]));
for(const row of oldMap.files){
 const current=byPath.get(row.path);need(current!==undefined,"all old input paths retained:"+row.path);
 if(row.path==="tools/audit_fixed_interval_manifests.py"){need(eq(current.identity,pin("hook")),"only current interval input pin changes");}
 else need(eq(current,row),"literal old input tuple:"+row.path);
}
for(const row of map.files)need(safe(row.path)&&row.mode==="100644"&&row.type==="blob"&&Number.isSafeInteger(row.identity.bytes)&&row.identity.bytes<=1048576,"bounded regular file:"+row.path);
for(const row of map.files.filter(r=>!r.path.startsWith("tools/")))need(safe(paths[row.path]),"safe exact CI fixture:"+row.path);
for(const row of index.files)need(eq(byPath.get("fixtures/fixed99-ffba/"+row.file).identity,row.identity),"all16 fixture bodies in map:"+row.file);
need(eq(byPath.get("fixtures/fixed99-ffba/index.json").identity,pin("fixture-index")),"whole fixture index in map");
for(const[path,role]of [["tools/audit_fixed99_ffba_manifests.py","helper"],["tools/fixed99_ffba_manifest_bindings.json","table"],["tools/tests/test_audit_fixed99_ffba_manifests.py","tests"]])need(eq(byPath.get(path).identity,pin(role)),"whole proposed output in map:"+path);
need(runner.includes("before = inputs()")&&runner.includes("after = inputs()")&&runner.includes("before == after == expected_inputs"),"all whole inputs rechecked before and after");
need(runner.includes("total_run == 186 and started_ids == EXPECTED_IDS and passed_ids == EXPECTED_IDS")&&runner.includes("not any(counts.values())"),"every actual method required no omissions");
need(runner.includes('P196_FIXED99_FFBA_186_RESULT ')&&runner.includes('fixed99-ffba-186.json'),"bounded stdout count and complete report");
need(eq(runtime.literal_controller,oldRuntime.literal_controller)&&eq(runtime.unfiltered_repository_discovery,oldRuntime.unfiltered_repository_discovery),"literal public controller and unfiltered full discovery");
need(runtime.owned_case_stage.argv[4]===runner&&eq(runtime.exact_test_map,pin("test-map"))&&runtime.complete_input_count===66&&runtime.complete_input_bytes===14416093,"runtime stage exact bodies accounting");
need(runtime.current_target===null&&runtime.execution_authority===null&&runtime.activation_parent===null&&runtime.actual_workflow===null,"runtime proposal remains unbound");
need(eq(runtime.required_owned_groups.map(g=>g.methods),[66,40,40,40])&&runtime.fixture_ci_files.length===52,"runtime four groups and fixture locations");
need(runtime.origin_admission.current_default20_and_exact24_unchanged===true&&runtime.origin_admission.combined_request_cardinality===null&&runtime.origin_admission.selected_profile===null,"no fabricated combined origin profile");
need(eq(runtime.origin_admission.FFBA_existing_alias_context,pin("existing-owner")),"genuine existing alias owner context bound");
need(eq(runtime.production_delta,S.production_delta)&&S.production_delta.length===4&&eq(S.production_delta.map(x=>x.kind),["M","A","A","A"]),"exact1M3A tools-only proposal");
const deriv=o("derivation"),sem=o("semantic-RESULT");
need(eq(deriv.table,pin("table"))&&deriv.summary.checks===64657&&deriv.summary.unique_checks===30&&deriv.summary.complete_identity_fields===3014,"exact complete table derivation receipt");
need(deriv.Python===null&&deriv.actual_membership===null&&deriv.origin_profile===null,"derivation qualification literal");
need(eq(deriv.inputs.builder,pin("builder"))&&eq(deriv.inputs.routes,pin("route-map")),"derivation exact input pins");
need(sem.status==="PASS_SOURCE_DATA_MODELS_ONLY"&&sem.checks===6036,"exact semantic source-data receipt");
let dataReproduced=false;
if(mode==="all"){
 const derived=new Function(raw.builder)()(H,raw["original-pack"],raw["route-map"]);
 need(derived.table_raw===raw.table&&eq(derived.table_pin,pin("table"))&&eq(derived.selection_pin,deriv.selection)&&eq(derived.summary,deriv.summary)&&eq(derived.conditions,deriv.conditions),"complete original16 table derivation exact replay");
 const observed=new Function(raw["semantic-checker"])()(H,raw["original-pack"],raw.table);
 need(JSON.stringify(observed,null,2)+"\n"===raw["semantic-RESULT"],"complete6036 semantic source-data replay");
 const pack=o("original-pack");need(eq(H.pin(raw["original-pack"]),deriv.inputs.pack),"original whole pack identity");
 for(const r of pack.records){need(eq(H.pin(r.complete_utf8),r.identity)&&eq(r.identity,table[r.identity.git_blob].identity),"whole original byte join:"+r.identity.git_blob);}
 dataReproduced=true;
}
need(S.current_Python_cases===null&&S.required_future_cases===186&&S.required_new_cases===40,"unrun Python domain explicitly separate");
return {schema:"p196.fixed99-FFBA-adapter.source-review.v1",status:"PASS_SOURCE_ONLY",mode,source:H.pin(sourceRaw),conditions:checks,check_count:checks.length,pairs:5,spans,old_methods_preserved:146,new_methods_unrun:40,required_future_cases:186,input_files:66,input_bytes:14416093,whole_original_bodies:16,original_role_versions:17,source_rows:40,field_projections:915,complete_nested_pins:3014,data_reproduced:dataReproduced,table_derivation:pin("derivation"),semantic_check:pin("semantic-RESULT"),Python:null,actual_membership:null,origin_profile:null,authority:null,original_endpoint_requests:0,ref_updates:[],qualification:"Source and JavaScript data checks only. Existing whole source/history carry is explicit; no Python, physical target, origin admission or native acceptance is inferred."};
};
