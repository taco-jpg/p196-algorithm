"use strict";
return function checkInitialIntake(X,H){
 const checks=[],models=[],need=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),clone=v=>JSON.parse(JSON.stringify(v));
 const R=X.before,N=X.after,S=X.spec,C=X.correspondence,J=p=>JSON.parse(N[p].text);
 const pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
 function splice(body,s){
  const b=H.utf8(body),o=H.utf8(s.old_text);need(Number.isInteger(s.at)&&s.at>=0&&s.at+o.length<=b.length,"bounded UTF8 span");
  let ok=true;for(let i=0;i<o.length;i++)if(b[s.at+i]!==o[i])ok=false;need(ok,"whole removed span exact");
  let n=0,i=0;while(n<s.at){const p=body.codePointAt(i);n+=p<128?1:p<2048?2:p<65536?3:4;i+=p>65535?2:1;}
  need(n===s.at&&body.slice(i,i+s.old_text.length)===s.old_text,"UTF8 codepoint boundary");
  return body.slice(0,i)+s.new_text+body.slice(i+s.old_text.length);
 }
 need(Object.keys(R).length===33,"whole predecessor33 records");
 for(const [p,r] of Object.entries(R))need(pinEq(H.pin(r.text),r.identity),"whole predecessor "+p);
 need(Object.keys(N).length===14&&C.pairs.length===14,"exact current14 afterimages/pairs");
 let spans=0;
 for(const pair of C.pairs){
  const p=pair.path;need(!!R[p]&&!!N[p],"pair domain "+p);
  need(pair.before.utf8===R[p].text&&pinEq(pair.before.identity,H.pin(pair.before.utf8)),"whole before "+p);
  need(pair.after.utf8===N[p].text&&pinEq(pair.after.identity,H.pin(pair.after.utf8)),"whole after "+p);
  let f=pair.before.utf8;for(const s of pair.forward)f=splice(f,s);need(f===pair.after.utf8,"whole forward "+p);
  let r=pair.after.utf8;for(const s of pair.inverse)r=splice(r,s);need(r===pair.before.utf8,"whole inverse "+p);
  need(eq(pair.inverse,pair.forward.slice().reverse().map(s=>({at:s.at,old_text:s.new_text,new_text:s.old_text}))),"complete inverse span order "+p);
  spans+=pair.forward.length;
 }
 need(spans===34&&C.counts.sequential_forward_spans===34&&C.counts.sequential_inverse_spans===34,"exact34 spans each way");
 function functions(s){
  const all=[...s.matchAll(/^([ \t]*)(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];
  return all.filter(x=>/^ *def /.test(x[0])).map(x=>{let end=s.length;for(const n of all){if(n.index>x.index&&n[1].length<=x[1].length){end=n.index;break;}}return {name:x[2],indent:x[1].length,body:s.slice(x.index,end)};});
 }
 const beforeCore=functions(R["source/collect_native_zip.py"].text),afterCore=functions(N["source/collect_native_zip.py"].text);
 need(beforeCore.length===33&&afterCore.length===33,"all33 collector function names");
 const coreChanged=[];
 beforeCore.forEach((a,i)=>{const b=afterCore[i];need(a.name===b.name&&a.indent===b.indent,"same core declaration "+a.name);if(a.body!==b.body)coreChanged.push(a.name);else need(true,"literal complete core "+a.name);});
 need(eq(coreChanged,["validate_inputs"]),"only bounded validate_inputs body changes");
 const beforeAll=functions(R["source/test_original_custody.py"].text),afterAll=functions(N["source/test_original_custody.py"].text);
 const bt=beforeAll.filter(x=>x.name.startsWith("test_")),at=afterAll.filter(x=>x.name.startsWith("test_"));
 need(bt.length===22&&at.length===22,"all22 original fixture names retained");
 const testsChanged=[];
 beforeAll.forEach((a,i)=>{const b=afterAll[i];need(a.name===b.name&&a.indent===b.indent,"same fixture declaration "+a.name);if(a.body!==b.body)testsChanged.push(a.name);else need(true,"literal complete fixture/helper "+a.name);});
 need(eq(testsChanged,["test_08_exact_repository_original_and_publication_scope"]),"only test08 changes among all fixture functions");
 const h=N["source/collect_native_zip.py"].text,t=N["source/test_original_custody.py"].text,w=N["source/original-evidence-custody.yml"].text;
 for(const token of ["WORK_SECONDS, TOTAL_SECONDS = 480, 660","MAX_EXPANDED, MAX_MEMBER, MAX_ENTRIES = 32 * 1024**2, 16 * 1024**2, 128","MAX_ARCHIVE = 8 * 1024**2","EXPECTED_REGULAR = None","MAX_JSON, MAX_COMMAND, CHUNK = 2 * 1024**2, 1024**2, 64 * 1024","FULL_EXPANDED = 64 * 1024**2","OPAQUE_BACKUP_EXPIRY_MARGIN = 86400 + 20 * 60"])
  need(h.includes(token)&&R["source/collect_native_zip.py"].text.includes(token),"literal resource gate "+token);
 for(const name of ["bind_input","publish_commit","remote_head","durable_claim","fresh_metadata","download_original","stage_complete_original_backup","scan_and_retain","finish","backup_only","describe_opaque_backup","main"]){
  need(beforeCore.find(x=>x.name===name).body===afterCore.find(x=>x.name===name).body,"complete critical mechanism "+name);
 }
 const authBefore=beforeCore.find(x=>x.name==="validate_inputs").body,authAfter=afterCore.find(x=>x.name==="validate_inputs").body;
 const change=S.files["source/collect_native_zip.py"].changes[4];
 need(authBefore.replace(change.old_text,change.new_text)===authAfter,"validate_inputs exact authorization-only replacement");
 need(!/SUPPLEMENTAL_TRANSFER_CONTEXT/.test(h)&&h.includes("INITIAL_TRANSFER_CONTEXT"),"only initial operative scope constant");
 need(h.includes('PARENT = "'+S.proposed_parent+'"')&&h.includes('CURRENT_EXECUTOR, CURRENT_FENCE = "301", 32'),"current parent/fence constants");
 const ctxLine=h.split("\n").find(s=>s.startsWith("INITIAL_TRANSFER_CONTEXT = json.loads("));
 const ctx=JSON.parse(JSON.parse(ctxLine.slice("INITIAL_TRANSFER_CONTEXT = json.loads(".length,-1)));
 need(eq(ctx,S.initial_transfer),"whole initial context exact");
 const guard=a=>a!==null&&typeof a==="object"&&!Array.isArray(a)
  &&a.authorizer_task==="/root"&&a.action==="COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"
  &&typeof a.original_zip_prior_acquisitions==="number"&&Number.isInteger(a.original_zip_prior_acquisitions)&&a.original_zip_prior_acquisitions===0
  &&typeof a.maximum_original_zip_acquisitions==="number"&&Number.isInteger(a.maximum_original_zip_acquisitions)&&a.maximum_original_zip_acquisitions===1
  &&eq(a.initial_transfer,ctx)&&a.current_executor==="301"&&a.current_fence===32
  &&typeof a.reference==="string"&&!!a.reference.trim();
 const synthetic={authorizer_task:"/root",action:"COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY",original_zip_prior_acquisitions:0,maximum_original_zip_acquisitions:1,initial_transfer:clone(ctx),current_executor:"301",current_fence:32,reference:"OWNED_SYNTHETIC_NOT_AUTHORITY"};
 const model=(label,value,expected)=>{const observed=!!guard(value);models.push({label,expected,observed,pass:observed===expected,qualification:"Pure-JS finite projection of exact inspected authorization conjuncts; not Python or genuine authority."});need(observed===expected,"qualified model "+label);};
 model("owned initial0→1 positive",synthetic,true);
 for(const [key,value] of [["action","TRANSFER_SINGLE_SUPPLEMENTAL_TERMINAL_ARCHIVE_DATA_ONLY"],["original_zip_prior_acquisitions",1],["original_zip_prior_acquisitions",true],["maximum_original_zip_acquisitions",0],["maximum_original_zip_acquisitions",2],["maximum_original_zip_acquisitions",true],["current_executor","other"],["current_fence",31],["reference",""],["reference","  "],["reference",null],["initial_transfer",null]]){
  const a=clone(synthetic);a[key]=value;model("reject "+key+" "+JSON.stringify(value),a,false);
 }
 for(const [key,value] of [["old_target_budgets_remain_closed",false],["original_ZIP_prior_acquisitions",1],["original_LOG_prior_acquisitions",1],["maximum_initial_ZIP_acquisitions",2],["maximum_initial_LOG_acquisitions",1],["cumulative_maximum_original_ZIP_acquisitions",2],["cumulative_maximum_original_LOG_acquisitions",1],["exact_Root_reviewed_INPUT_artifact_required",false],["reuse_of_prior_authority",true],["reset_of_prior_budget",true],["automatic_retry",true],["native_acceptance",true],["run_id",1],["attempt",2],["job_id",1],["controller","0".repeat(40)],["controller_tree","0".repeat(40)],["source_candidate","0".repeat(40)],["source_tree","0".repeat(40)],["predecessor_SOURCE",null],["original_ZIP_prior_acquisitions",true]]){
  need(!eq(ctx[key],value),"negative changes actual context "+key);
  const a=clone(synthetic);a.initial_transfer[key]=value;model("reject changed scope "+key+" "+JSON.stringify(value),a,false);
 }
 const altered=clone(synthetic);altered.initial_transfer.predecessor_SOURCE.sha256="0".repeat(64);model("reject changed closed predecessor identity",altered,false);
 for(const [i,a] of [null,[],false,{}].entries())model("reject malformed authorization "+i,a,false);
 need(t.includes('actual_activation_guard("ROOT_AUTHORIZATION", authorization=authorization)')&&t.includes('changed["initial_transfer"][field] = wrong'),"test08 exercises actual production guard and real context negatives");
 for(const s of ["old_claim_wins","update_wins_before_claim","update_between_last_check_and_push","REAL_PUBLISH_COMMIT","EXPECTED_HEAD_UPDATE_CONTEXT","ISOLATED_CONTROL_PARENT"])need(t.includes(s),"retained actual-guard/race fixture "+s);
 need(t.includes("result.testsRun == 22")&&t.includes("not result.skipped")&&t.includes("not result.expectedFailures")&&t.includes("not result.unexpectedSuccesses")&&t.includes("not FORBIDDEN_ATTEMPTS"),"mandatory actual22/no-skip/no-forbidden gate");
 const oldW=R["source/original-evidence-custody.yml"].text;
 const boundary="      - name: Check synthetic custody regressions before original acquisition";
 need(w.slice(w.indexOf(boundary))===oldW.slice(oldW.indexOf(boundary)).replace("name: Reserve and transfer the single supplemental original ZIP","name: Reserve and collect the single current-target original ZIP"),"whole workflow fixture/collection/opaque/backup tail literal except exact title");
 for(const s of ["github.event.created == false","github.event.deleted == false","github.event.forced == false","github.event.after == github.sha","github.run_attempt == 1","cancel-in-progress: false","timeout-minutes: 20","python3 -I -B controls/test_original_custody.py","--kill-after=5s 45s","--kill-after=10s 690s","--kill-after=10s 170s","retention-days: 30","preflight.bind_input(request)"])
  need(w.includes(s),"retained workflow gate "+s);
 need(w.indexOf("preflight.bind_input(request)")<w.indexOf(boundary)&&w.indexOf(boundary)<w.indexOf("name: Reserve and collect"),"actual preflight then22 then acquisition");
 need(!/52441574576|18129955145|df915165|bae9e584|SUPPLEMENTAL_TRANSFER_CONTEXT/.test(w),"no operative old target/grant/branch constants");
 need(w.includes('(52508374659, 1, 162447547240, "native")')&&w.includes(S.known_target.controller)&&w.includes(S.known_target.source_candidate)&&w.includes(S.known_target.source_tree),"workflow exact fixed new target");
 need(w.includes('request["control_parent"] == "'+S.proposed_parent+'"')&&w.includes("github.event.before == '"+S.proposed_parent+"'"),"both strict parent guards match");
 const priorLine=w.split("\n").find(s=>s.includes('assert subject["prior_evidence"] == json.loads('));
 const list=JSON.parse(JSON.parse(priorLine.slice(priorLine.indexOf("json.loads(")+11,-1)));
 need(eq(list,S.prior_evidence),"exact three current bounded prior descriptors in preflight");
 for(const r of S.prior_evidence){
  need(/^[a-z][a-z0-9_-]{0,79}$/.test(r.role)&&r.bytes>0&&r.bytes<=2*1024**2,"lowercase bounded prior "+r.role);
  need(!!X.prior_records[r.git_blob]&&pinEq(H.pin(X.prior_records[r.git_blob].text),r),"complete current prior read "+r.role);
 }
 need(X.current_producer_actual.actual.commit===S.known_target.controller&&X.current_producer_actual.actual.tree===S.known_target.controller_tree,"whole current producer actual scope");
 need(X.current_producer_actual.complete_rendered_workflow_utf8.includes("name: final-integrated-migration-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}"),"expected artifact name derives from actual current producer workflow");
 const input=J("templates/input.json"),request=J("templates/request.json"),opaque=J("templates/opaque-original-backup.json"),review=J("templates/Root-review.json"),manifest=J("templates/control-manifest.json");
 need(eq(Object.keys(input).sort(),Object.keys(JSON.parse(R["templates/input.json"].text)).sort()),"unchanged exact INPUT key domain");
 for(const k of ["run_id","attempt","job_id","job_name","controller","source_candidate","source_tree","head_branch"])need(input[k]===S.known_target[k],"fixed INPUT target "+k);
 need(input.evidence_kind==="native-full"&&input.artifact.name===S.known_target.expected_artifact_name,"same full kind/current expected artifact name");
 for(const k of ["id","bytes","sha256","created_at"])need(input.artifact[k]===null,"unknown real artifact "+k);
 for(const k of ["run_conclusion","job_conclusion","expected_steps"])need(input[k]===null,"unknown real terminal "+k);
 need(eq(input.opaque_original_backup,opaque)&&eq(input.prior_evidence,S.prior_evidence),"exact INPUT capability/current prior joins");
 need(opaque.enabled===false&&opaque.original_run_id===52508374659&&opaque.original_attempt===1,"disabled exact new opaque target");
 for(const k of ["destination_artifact","original_artifact_bytes","original_artifact_id","original_artifact_sha256","original_expires_at","root_authorization_reference"])need(opaque[k]===null,"unbound opaque "+k);
 for(const k of ["access_classification","git_export_authorized","member_validation_status","native_acceptance_authorized","repository","retention_days","schema"])need(eq(opaque[k],JSON.parse(R["templates/opaque-original-backup.json"].text)[k]),"literal opaque protection "+k);
 need(request.enabled===false&&request.branch===null&&request.independent_source_review===null&&request.authorization.reference===null,"request no executable authority");
 need(request.control_parent===S.proposed_parent&&eq(request.input,input),"request parent/whole INPUT");
 need(eq(request.limits,JSON.parse(R["templates/request.json"].text).limits),"unchanged exact selected runtime profile");
 need(eq(request.authorization.initial_transfer,S.initial_transfer)&&request.authorization.current_fence===32&&request.authorization.assembly_fence===30,"request current scope/fences");
 need(request.authorization.action==="COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"&&request.authorization.original_zip_prior_acquisitions===0&&request.authorization.maximum_original_zip_acquisitions===1,"request initial0→1 exact");
 need(!("supplemental_transfer" in request.authorization),"no operative supplemental authorization");
 model("disabled template has no genuine reference",request.authorization,false);
 for(const k of ["status","reviewer_task","actual_source_read","evidence"])need(review[k]===null,"Root review pending "+k);
 need(review.subject.workflow===null&&review.subject.input===null&&pinEq(review.subject.source,N["source/collect_native_zip.py"].identity)&&pinEq(review.subject.tests,N["source/test_original_custody.py"].identity),"pending Root subject/current executable pins");
 need(manifest.activation===null&&Object.keys(manifest.files).length===5,"inactive exact five-file manifest");
 for(const p of [".github/workflows/original-evidence-custody.yml","controls/independent-source-review.json","controls/request.json"])need(manifest.files[p]===null,"pending actual control "+p);
 need(pinEq(manifest.files["controls/collect_native_zip.py"],N["source/collect_native_zip.py"].identity)&&pinEq(manifest.files["controls/test_original_custody.py"],N["source/test_original_custody.py"].identity),"manifest exact helper/tests");
 const rendering=J("rendering-contract.json"),contract=J("contract.json"),recipe=J("instantiation-recipe.json"),sm=J("source-manifest.json"),roles=J("full-role-expectations.json"),race=J("activation-race-proof.json");
 need(rendering.tokens.length===6&&rendering.total_exact_substitutions===8,"only six/eight deferred render substitutions");
 for(const q of rendering.tokens)need(q.value===null&&w.split(q.token).length-1===q.occurrences,"unbound exact workflow token "+q.token);
 for(const k of ["selected_terminal_token_values","complete_sequential_forward","complete_sequential_inverse","expected_rendered_workflow","terminal_binding","terminal_evidence","actual_INPUT","actual_authority","actual_controller","actual_rendered_workflow"])need(rendering[k]===null,"unrendered actual "+k);
 need(pinEq(rendering.fixed_workflow,N["source/original-evidence-custody.yml"].identity),"rendering selects current inert workflow");
 need(eq(contract.bounds,JSON.parse(R["contract.json"].text).bounds)&&eq(sm.limits,contract.bounds)&&eq(recipe.unchanged_bounds,contract.bounds),"all existing bounds literal through metadata");
 need(contract.bounds.compressed_max===8388608&&contract.bounds.expanded_max===67108864&&contract.bounds.member_max===16777216&&contract.bounds.central_entries_max===128,"unchanged four archive capacity limits");
 for(const k of ["actual_compressed_fit","actual_regular_files","central_entry_fit","expanded_fit","member_fit","metadata_compressed_bytes","metadata_size_fits_existing_cap"])need(contract.capacity_qualification[k]===null,"honest unknown capacity "+k);
 need(eq(recipe.capacity_qualification,contract.capacity_qualification),"recipe fit qualification literal");
 for(const body of [contract,recipe,sm,race])for(const [k,v] of Object.entries(body.actual))need(v===null,"no actual credit "+body.schema+" "+k);
 need(roles.reported_expected_regular_files===null&&roles.regular_members_predicate===null&&roles.actual_original_inventory===null&&roles.native_outcome===null,"no inherited member count/outcome");
 need(roles.required_preservation===JSON.parse(R["full-role-expectations.json"].text).required_preservation,"whole member-preservation obligation literal");
 const budget=contract.original_budget;
 for(const [k,v] of Object.entries({prior_original_ZIP:0,prior_original_LOG:0,maximum_additional_ZIP:1,maximum_additional_LOG:0,cumulative_maximum_ZIP:1,cumulative_maximum_LOG:0,metadata_GETs:3,delivery_followups_max:1,automatic_retry:false,old_budgets_reopened:false,old_grants_reused:false,current_authority_issued:false,collector_LOG_requests:0}))need(budget[k]===v,"initial budget "+k);
 need(eq(sm.original_budget,budget)&&sm.current_executor==="301"&&sm.assembly_fence===30&&sm.transport_fence===32&&sm.organization_fence===36,"manifest budget/current ownership");
 for(const [k,p] of Object.entries({contract:"contract.json",recipe:"instantiation-recipe.json",rendering:"rendering-contract.json",activation_exclusion:"activation-race-proof.json",expected_roles:"full-role-expectations.json",helper:"source/collect_native_zip.py",tests:"source/test_original_custody.py",workflow:"source/original-evidence-custody.yml"}))need(pinEq(sm[k],N[p].identity),"selected whole manifest dependency "+k);
 for(const [p,v] of Object.entries(sm.templates))need(pinEq(v,N[p].identity)&&pinEq(recipe.templates[p],v),"template pin propagation "+p);
 for(const [k,p] of Object.entries({contract:"contract.json",rendering:"rendering-contract.json",expected_roles:"full-role-expectations.json",source:"source/collect_native_zip.py",tests:"source/test_original_custody.py",workflow:"source/original-evidence-custody.yml",activation_exclusion:"activation-race-proof.json"}))need(pinEq(recipe[k],N[p].identity),"recipe current dependency "+k);
 const act=contract.activation_contract;need(eq(recipe.activation_contract,act)&&eq(rendering.activation_contract,act),"one exact activation contract");
 need(act.branch===null&&act.ref===null&&act.after===null&&act.before===S.proposed_parent&&act.sole_parent===S.proposed_parent&&act.created===false&&act.deleted===false&&act.forced===false,"inert expected-parent contract");
 need(act.fresh_inert_seed_required&&act.seed_is_collector_activation===false&&act.maximum_executable_activations===1&&!act.automatic_retry&&!act.force&&!act.delete&&!act.reset,"seed is not executable activation/retry");
 need(recipe.exact_control_files.length===6&&eq(recipe.exact_control_files,JSON.parse(R["instantiation-recipe.json"].text).exact_control_files),"same exact six-file control domain");
 need(sm.required_branch===null&&sm.exact_original_artifact===null&&sm.expected_rendered_workflow===null&&sm.terminal_outcome===null,"manifest actual selection unbound");
 need(eq(contract.complete_custody,JSON.parse(R["contract.json"].text).complete_custody),"all complete/privacy/failure custody requirements literal");
 return {schema:"p196.current-native-initial-intake.author-checks.v1",status:"PASS_STATIC_SOURCE_ONLY",checks,qualified_JS_models:models,
  summary:{conditions:checks.length,failures:checks.filter(x=>!x.pass).length,qualified_models:models.length,whole_pairs:14,forward_spans:34,inverse_spans:34,collector_functions:33,literal_collector_function_bodies:32,changed_collector_functions:coreChanged,fixture_names:22,literal_fixture_method_bodies:21,changed_fixture_functions:testsChanged},
  actual_Python22:null,actual_terminal_metadata:null,actual_INPUT:null,actual_authority:null,actual_controller:null,original_requests:0,ref_mutations:0,native_acceptance:null};
};