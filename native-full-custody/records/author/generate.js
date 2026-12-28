function generateFullCustody(C,H,J,pair){
 const B=C.base, out={}, mutationLog=[];
 const make=(path,body,role="current SOURCE")=>out[path]={path,role,identity:H.pin(body),complete_utf8:body};
 const json=(path,obj,role)=>make(path,J(obj),role);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const fixed={
  run_id:52378968694,attempt:1,job_id:162014234564,job_name:"native",
  controller:"ebdd86588eabbf104fcd10306562d1d2b7cc68ab",
  controller_tree:"5dc64578fae122352144fe52b39096f4da5037bf",
  source_candidate:"00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1",
  source_tree:"cf93856c95ce7cdbc468fee77003b0610adbdadd",
  head_branch:"maintenance/subject-migration-final-full301-f23-f25-r1",
  evidence_kind:"native-full",
  expected_artifact_name:"final-integrated-migration-52378968694-1"
 };
 const profile={expanded_bytes:67108864,member_bytes:16777216,entries:128,regular_members:null,work_seconds:480,total_seconds:660};
 const ownership={executor:"301",assembly_fence:25,transport_fence:27};
 const priors=[
  {role:"full-source-index",...C.full_index},
  {role:"full-independent-source-review",...C.full_peer}
 ];
 const input={
  artifact:{bytes:null,created_at:null,id:null,name:fixed.expected_artifact_name,sha256:null},
  attempt:fixed.attempt,controller:fixed.controller,evidence_kind:fixed.evidence_kind,
  expected_steps:null,head_branch:fixed.head_branch,job_conclusion:null,job_id:fixed.job_id,
  job_name:fixed.job_name,opaque_original_backup:null,prior_evidence:priors,
  run_conclusion:null,run_id:fixed.run_id,source_candidate:fixed.source_candidate,source_tree:fixed.source_tree
 };
 let workflow=B["source/original-evidence-custody.yml"].complete_utf8;
 function replace(old,neu,label,count=1){const seen=workflow.split(old).length-1;if(seen!==count)throw Error("Workflow span "+label+" expected "+count+" got "+seen);workflow=workflow.split(old).join(neu);mutationLog.push({label,old,new:neu,occurrences:count});}
 function replaceLine(prefix,newLine,label){const rows=workflow.split("\n").filter(x=>x.trimStart().startsWith(prefix));if(rows.length!==1)throw Error("Unique workflow line "+label);replace(rows[0],rows[0].slice(0,rows[0].length-rows[0].trimStart().length)+newLine,label);}
 replace("name: Collect one Root-bound original evidence ZIP (DATA only)","name: Collect one frozen FULL original evidence ZIP (DATA only)","title");
 replace("maintenance/subject-migration-evidence-custody-52388701836-18089755675-full-originals-control1","UNBOUND_FULL_CONTROL_BRANCH","derived target control branch",3);
 replaceLine('assert request["limits"] == ','assert request["limits"] == {"expanded_bytes":67108864,"member_bytes":16777216,"entries":128,"regular_members":None,"work_seconds":480,"total_seconds":660}',"existing native-full64 profile");
 replaceLine('assert subject["evidence_kind"] == ','assert subject["evidence_kind"] == "native-full"',"FULL evidence kind");
 replaceLine('assert (subject["run_id"], subject["attempt"], subject["job_id"], subject["job_name"]) == ',`assert (subject["run_id"], subject["attempt"], subject["job_id"], subject["job_name"]) == (${fixed.run_id}, 1, ${fixed.job_id}, "native")`,"fixed run/job");
 for(const key of ["controller","source_candidate","source_tree","head_branch"])replaceLine(`assert subject["${key}"] == `,`assert subject["${key}"] == "${fixed[key]}"`,"frozen "+key);
 replaceLine('assert (subject["run_conclusion"], subject["job_conclusion"]) == ','assert (subject["run_conclusion"], subject["job_conclusion"]) == (UNBOUND_FULL_RUN_CONCLUSION, UNBOUND_FULL_JOB_CONCLUSION)',"pending exact terminal conclusions");
 replaceLine('assert subject["artifact"] == ','assert subject["artifact"] == UNBOUND_FULL_ARTIFACT\n          assert subject["artifact"]["name"] == "final-integrated-migration-52378968694-1"',"pending exact artifact identity and frozen name");
 replaceLine('assert subject["expected_steps"] == ','assert subject["expected_steps"] == UNBOUND_FULL_EXPECTED_STEPS',"pending complete terminal steps");
 replaceLine('assert subject["prior_evidence"] == ','assert subject["prior_evidence"] == '+JSON.stringify(priors),"two exact small source receipts");
 replaceLine('assert opaque["original_expires_at"] == ','assert opaque["original_expires_at"] == UNBOUND_FULL_ORIGINAL_EXPIRY and opaque["retention_days"] == 1',"pending exact original expiry");
 make("source/collect_native_zip.py",B["source/collect_native_zip.py"].complete_utf8,"byte-exact current25-27 helper reuse");
 make("source/test_original_custody.py",B["source/test_original_custody.py"].complete_utf8,"byte-exact22 owned Python methods");
 make("source/original-evidence-custody.yml",workflow,"inert frozen FULL workflow template");
 json("templates/input.json",input,"inert exact-field INPUT; terminal values null");
 const request=JSON.parse(B["templates/request.json"].complete_utf8);
 request.input=input;request.branch=null;request.limits=profile;request.enabled=false;request.authorization.reference=null;request.independent_source_review=null;
 json("templates/request.json",request,"inert Root-only request");
 const backup=JSON.parse(B["templates/opaque-original-backup.json"].complete_utf8);
 Object.assign(backup,{original_run_id:fixed.run_id,original_attempt:1,original_artifact_id:null,original_artifact_bytes:null,original_artifact_sha256:null,destination_artifact:null,original_expires_at:null,retention_days:1,root_authorization_reference:null,enabled:false});
 json("templates/opaque-original-backup.json",backup,"inert mandatory same-access opaque capability");
 const rootReview=JSON.parse(B["templates/Root-review.json"].complete_utf8);
 rootReview.subject={source:out["source/collect_native_zip.py"].identity,workflow:out["source/original-evidence-custody.yml"].identity,tests:out["source/test_original_custody.py"].identity,input:null};
 rootReview.qualification="Inactive Root-only SOURCE_CONTROL for exact frozen FULL52378968694/1/job162014234564, source00e9/cf938 and controller ebdd86588eabbf104fcd10306562d1d2b7cc68ab. Current assembly25/transport27. Root must bind exact terminal provider metadata, complete final INPUT, mandatory enabled same-access opaque capability and the rendered workflow before acquisition. Custody may preserve provider failure; it grants no FULL/native/replay acceptance. Historical23/25 producer authority is unchanged and is not collector authority.";
 json("templates/Root-review.json",rootReview,"inert genuine SOURCE_CONTROL shape");
 const cm=JSON.parse(B["templates/control-manifest.json"].complete_utf8);
 cm.files[".github/workflows/original-evidence-custody.yml"]=out["source/original-evidence-custody.yml"].identity;
 cm.files["controls/collect_native_zip.py"]=out["source/collect_native_zip.py"].identity;
 cm.files["controls/test_original_custody.py"]=out["source/test_original_custody.py"].identity;
 cm.qualification="Inactive six-leaf template. The workflow identity is the inert SOURCE template until Root renders the six token families; then its actual identity must replace this slot and the SOURCE_CONTROL subject. Only Root binds genuine review/request identities and activation after independent SOURCE/INPUT/actual checks. All22 owned Python methods remain exact and must pass under the unchanged45s gate before any original request.";
 json("templates/control-manifest.json",cm,"inert exact six-leaf control manifest");
 const tokenTable=[
  {token:"UNBOUND_FULL_CONTROL_BRANCH",occurrences:3,value_type:"branch string",source:"maintenance/subject-migration-evidence-custody-52378968694-<actual artifact id>-full-originals-control1",render_rule:"Replace literal token only, using decimal validated artifact id and the fixed prefix/suffix."},
  {token:"UNBOUND_FULL_RUN_CONCLUSION",occurrences:1,value_type:"Python string literal",source:"complete terminal run.conclusion; success or failure"},
  {token:"UNBOUND_FULL_JOB_CONCLUSION",occurrences:1,value_type:"Python string literal",source:"complete terminal job.conclusion; success or failure"},
  {token:"UNBOUND_FULL_ARTIFACT",occurrences:1,value_type:"Python exact dict expression",source:"Complete INPUT.artifact with exact id/name/bytes/sha256/created_at",render_rule:"Use json.loads(<properly quoted ASCII JSON string>) or a valid exact Python literal. No unescaped source interpolation."},
  {token:"UNBOUND_FULL_EXPECTED_STEPS",occurrences:1,value_type:"Python exact list expression",source:"Entire terminal provider step name/conclusion list, unique names and at most32; do not omit failed/skipped steps",render_rule:"Use json.loads(<properly quoted ASCII JSON string>) or a valid exact Python literal."},
  {token:"UNBOUND_FULL_ORIGINAL_EXPIRY",occurrences:1,value_type:"Python string literal",source:"Exact actual artifact.expires_at"}
 ];
 json("rendering-contract.json",{
  schema:"p196.frozen-full-original-custody.finite-rendering.v1",status:"SOURCE_ONLY_NO_RENDERED_CONTROLLER",
  tokens:tokenTable,total_exact_substitutions:8,
  fixed_workflow:out["source/original-evidence-custody.yml"].identity,helper_unchanged:out["source/collect_native_zip.py"].identity,tests_unchanged:out["source/test_original_custody.py"].identity,
  terminal_binding:{run_id:fixed.run_id,attempt:1,job_id:fixed.job_id,expected_job_name:fixed.job_name,controller:fixed.controller,head_branch:fixed.head_branch,source_candidate:fixed.source_candidate,source_tree:fixed.source_tree,artifact_name:fixed.expected_artifact_name},
  required_before_render:["Run and job completed; exact IDs/controller/branch/job name and conclusions independently read.","Exact unexpired artifact belongs to the same run/controller/repository; compressed size>0 and<=8388608,64-hex digest, creation/expiry timestamps.","Complete actual steps have unique printable ASCII names and supported conclusions; at most32. A larger list is an unbound compatibility failure, not permission to drop steps.","Artifact member/expanded/privacy/CRC fit remains unmeasured until the one authorized intake.","One-day same-access opaque copy is genuinely Root-authorized and current_time+86400+87600<=actual original expiry.","Root grant/source review/final INPUT are distinct actual controls, not generated by this SOURCE."],
  full_literal_inverse:"After exact rendering, replace only the eight recorded token occurrences in reverse coordinates to recover this complete inert workflow. Every other byte must remain literal.",
  inactive_boundary:"Undefined Python sentinel names, null request branch/terminal values, disabled request/opaque template, null actual reviews and manifest activation block production use.",
  actual_rendered_workflow:null,actual_INPUT:null,actual_authority:null,actual_controller:null
 },"finite pending-field and render contract");
 const roleSpec={
  schema:"p196.frozen-full-original-custody.expected-role-provenance.v1",source_findings:C.findings_pin,source_correction:C.correction_pin,
  frozen_producer:fixed,source_expectations:clone(C.findings.inventory),
  qualification:"These are source-derived requirements, not an observed original inventory. The collector preserves every actual bounded entry and regular file, not only the47 required files. Directory entries, dynamic runtime logs and extra files consume the same128-entry envelope. The50 consumer original roles and separate original report are mapped later to actual retained identities. Custody success cannot replace fresh native/replay/FULL acceptance.",
  actual_original_inventory:null,actual_profile_fit:null,actual_consumer_admission:null
 };
 json("full-role-expectations.json",roleSpec,"exact source-derived role expectations; no observed inventory");
 const predecessor={fixture_source:C.fixture_source_pin,current25_27_binding:C.binding_pin,accepted_fixture_peer:C.peer_pin,accepted_fixture_root:C.root_peer_pin,qualification:"All exact predecessor bytes and original budgets remain historical. Current helperbbf and tests6df are reused unchanged; this distinct frozen FULL target has no issued acquisition authority."};
 const actual={Python22:null,Python_syntax:null,terminal_provider_metadata:null,compressed_fit:null,expanded_fit:null,member_fit:null,entry_fit:null,Root_SOURCE_CONTROL:null,Root_INPUT_review:null,Root_authority:null,opaque_authorization:null,activation:null,controller_commit:null,controller_tree:null,collector_run:null,final_request:null,control_manifest:null,original_ZIP:null,observed_members:null,DATA_commit:null,independent_DATA_review:null,consumer_admission:null,native_acceptance:null};
 const bounds={central_entries_max:128,regular_members:null,compressed_max:8388608,expanded_max:67108864,member_max:16777216,metadata_and_each_prior_max:2097152,prior_descriptors_max:4,command_stream_bytes_max:1048576,ordinary_backup_bytes_max:134217728,disk_reserve_bytes:536870912,work_seconds:480,total_seconds:660,outer_seconds:690,outer_grace_seconds:10,job_minutes:20,synthetic_methods:22,synthetic_seconds:45,synthetic_grace_seconds:5,opaque_retention_days:1,opaque_expiry_margin_seconds:87600};
 const budget={proposed_only:true,ZIP_max:1,LOG_max:0,ZIP_prior_acquisitions:0,metadata_GETs:3,delivery_followups_max:1,automatic_retry:false,current_authority_issued:false,old_budgets:"CLOSED_UNCHANGED",worker_rerun:false,native_rerun:false};
 const contract={
  schema:"p196.frozen-full-original-custody.contract.v1",status:"SOURCE_ONLY_FROZEN_FULL_PENDING_TERMINAL_AND_GENUINE_CONTROLS",author_task:"/root/portable_final_gate_context",repository:"taco-jpg/p196-algorithm",
  current_predecessor:predecessor,current_ownership:ownership,selected_existing_kind:"native-full",selected_existing_profile:"full64",original:{...fixed,artifact:input.artifact,actual_terminal_metadata:null,run_conclusion:null,job_conclusion:null,expected_steps:null,original_expires_at:null},
  parent:{commit:"682d49d01b369983335b0ed353319161e884b9f0",status:"Literal unchanged helper PARENT; no controller created"},
  sources:{helper:out["source/collect_native_zip.py"].identity,tests:out["source/test_original_custody.py"].identity,workflow:out["source/original-evidence-custody.yml"].identity},
  helper_delta:"Zero bytes changed from accepted current25/27 bbf2283 helper. All functions, archive/path/privacy/CRC/source-stability/original-call/authority/failed-custody predicates remain byte-exact.",
  tests_delta:"Zero bytes changed from6dfda09e. All22 method bodies remain literal; methods19-22 already exercise full64 exact selection,64MiB success,+1 rejection, mandatory opaque copy and unchanged bounds. No Python was executed during authorship.",
  workflow_delta:"Only fixed FULL target/profile/prior-receipt literals and inert terminal render tokens change. Existing checkout, source integrity,22-test command, claim/acquisition, failed custody, opaque upload, sanitized backup and total/job/time boundaries remain.",
  bounds,original_budget:budget,
  capacity_qualification:{fixed_existing_profile:true,compressed_fit:null,expanded_fit:null,member_fit:null,central_entry_fit:null,consumer_zip_envelope:268435456,qualification:"The consumer's256MiB ZIP allowance does not enlarge this collector's8MiB cap.47 required files do not establish actual128-entry fit. If terminal metadata exceeds8MiB, this SOURCE cannot be activated; no automatic cap increase, subset selection, truncation or repeat acquisition is permitted."},
  complete_custody:{original_publication:"Exact raw run/job/artifact metadata, complete whole ZIP, every central row and every complete bounded regular member are retained through the existing safe deterministic member destinations and exact original-name map.",preparse:"Whole compressed size/SHA and independent reread precede mandatory same-access opaque staging. native-full scan checks that staged whole original again before ZIP interpretation.",failure:"All prior rejection gates and failure statuses stay exact. Failed provider outcomes can be retained with exact source binding, but never promoted to native/FULL success. Partial/private/invalid bytes do not become public Git acceptance. Opaque backup is separately authorized same-access custody, never Git export permission.",finality:"Root later closes actual claim/DATA ancestry/ref, whole ZIP and member identities through ordinary saved Git and provider metadata. Embedded PENDING/upload fields remain literal. No new collector LOG or artifact retrieval is authorized here."},
  required_roles:out["full-role-expectations.json"].identity,rendering:out["rendering-contract.json"].identity,
  actual,author_actions:{original_requests:0,Python_executions:0,native_executions:0,control_issuances:0,ref_mutations:0,worker_reruns:0},
  source_selector_transcription_history:C.transcription,
  historical_fixture_contract:B["contract.json"].identity
 };
 json("contract.json",contract,"current bounded FULL custody contract");
 const templates=Object.fromEntries(Object.entries(out).filter(([path])=>path.startsWith("templates/")).map(([path,r])=>[path,r.identity]));
 const recipe={
  schema:"p196.frozen-full-original-custody.instantiation.v1",status:"INACTIVE_SOURCE_RECIPE_REQUIRES_TERMINAL_METADATA_AND_GENUINE_ROOT_CONTROLS",author_task:"/root/portable_final_gate_context",
  current_predecessor:predecessor,contract:out["contract.json"].identity,source:out["source/collect_native_zip.py"].identity,tests:out["source/test_original_custody.py"].identity,workflow:out["source/original-evidence-custody.yml"].identity,templates,
  rendering:out["rendering-contract.json"].identity,expected_roles:out["full-role-expectations.json"].identity,known_producer:fixed,
  required_parent:"682d49d01b369983335b0ed353319161e884b9f0",derived_branch_template:"maintenance/subject-migration-evidence-custody-52378968694-<actual artifact id>-full-originals-control1",proposed_exact_branch:null,
  exact_control_files:[".github/workflows/original-evidence-custody.yml","controls/collect_native_zip.py","controls/test_original_custody.py","controls/request.json","controls/independent-source-review.json","controls/source-manifest.json"],modes:"100644",
  tree_requirement:"Exactly six leaves, four directories, one workflow and sole682d parent. No candidate payload overlay or main/native mutation. Independent complete actual readback precedes activation.",
  profile:profile,unchanged_bounds:bounds,current_ownership:ownership,prior_evidence:priors,
  required_original_scope:{...budget,run_id:fixed.run_id,attempt:1,job_id:fixed.job_id,artifact_id:null},
  pending_terminal_fields:["artifact.id","artifact.bytes","artifact.sha256","artifact.created_at","opaque_original_backup.original_expires_at","run_conclusion","job_conclusion","expected_steps"],
  binding_order:[
   "Authenticate this independently reviewed SOURCE and complete prior8080/6d72 profile findings; the frozen40-hex controller and run/attempt/job/source candidate remain exact. The current source index/review prior receipts are evidence, not acquisition grants.",
   "After this exact original run and job terminate, obtain complete ordinary provider metadata only. Bind artifact name final-integrated-migration-52378968694-1, its actual positive id/bytes<=8MiB/digest/created_at/expires_at, unexpired flag, exact repository/run/controller relation, job name native and every actual unique step conclusion<=32. Do not invent missing values or chase another run.",
   "Fresh-check Root301 assembly25/transport27 and target priorZIP0/LOG0. Issue a distinct one-ZIP0-LOG, at-most-one-signed-delivery grant naming the fixed target; old producer23/25 authority and every old original budget remain historical.",
   "Issue a genuine mandatory same-access opaque capability for the exact compressed original, enabled true, retention1day, unchanged access/no-Git-export/no-native flags and a nonempty Root authorization reference. Require current_time+86400+87600<=actual expiry. No disabled/null capability can select full64.",
   "Complete INPUT only in the eight named terminal fields and opaque capability; all frozen IDs, source context, native-full kind and two selected small prior descriptors stay literal. The source-derived47/50 role counts are not actual archive member counts; regular_members remains null.",
   "Render exactly the eight token occurrences in six token families under the complete rendering contract, with valid safe Python literal encoding. Record whole forward/inverse from this inert workflow; no other workflow/helper/tests change. Recompute the rendered workflow triple.",
   "Encode actual final INPUT using unchanged helper encode(): sorted keys,indent2,ensure_ascii true plus LF. Root SOURCE_CONTROL must bind exact unchanged helper/tests, rendered workflow and encoded complete INPUT, statusPASS, actual_source_read true, reviewer/root and nonempty real evidence. The inert template cannot self-approve.",
   "Bind that genuine review and grant reference into request, current25/27 and exact full64 profile, enabled true only after acceptance. Derive the exact new control branch from run/artifact id. Bind the five other exact leaf identities in control-manifest and activationROOT_BOUND_AFTER_INDEPENDENT_REVIEW.",
   "Materialize only the six100644 control leaves, sole682d; independently read actual whole leaves, four raw directories, parent and fresh branch absence. Root alone performs the single first-created nonforced push/attempt1 after current time/leases/source/authority checks.",
   "Require actual source/hash/AST/final-INPUT preflight and all22 unchanged owned synthetic methods under45s+5s. Then durable claim precedes exactly three fresh metadata reads, one original ZIP request and at most one signed delivery. No alternate original or retry is implicit.",
   "Preserve complete exact whole ZIP and every actual bounded member, with existing128-entry/64MiB-expanded/16MiB-member/CRC/path/privacy/stability gates. Mandatory same-access opaque copy remains available for truthful failed intake; it does not authorize raw Git export of rejected bytes.",
   "Independently close ordinary Git DATA/claim/ref/parents/wholeZIP/member inventory and actual terminal collector/upload outcomes. Later map all50 consumer roles and separate report to their actual retained identities; keep dynamic logs and every extra actual member in custody. Failure remains failure and no native/replay/FULL credit follows from collector success."
  ],
  capacity_qualification:"Existing native-full profile selection only. Actual compressed or expanded/member/entry fit is unmeasured. The wider consumer ZIP/member envelope is not a collector allowance. No resource expansion, selected subset, original retry or native rerun is authored.",
  unchanged_Python_methods:22,new_Python_methods:0,actual_tests:null,actual_terminal_input_review:null,actual_Root_source_review:null,actual_authority:null,actual_request:null,actual_control_manifest:null,actual_controller:null,actual_branch:null,actual_original_zip:null,actual_DATA:null,actual_native_acceptance:null,
  historical_recipe:B["instantiation-recipe.json"].identity
 };
 recipe.binding_order[0]=recipe.binding_order[0].replace("prior8080/6d72","8020/6d72");
 json("instantiation-recipe.json",recipe,"complete finite inactive Root instantiation recipe");
 const manifest={
  schema:"p196.frozen-full-original-custody.source-manifest.v1",status:"SOURCE_ONLY_NO_ORIGINAL_AUTHORITY_OR_ACTUAL_FIT",author_task:"/root/portable_final_gate_context",repository:"taco-jpg/p196-algorithm",
  current_predecessor:predecessor,current_executor:"301",assembly_fence:25,transport_fence:27,
  helper:out["source/collect_native_zip.py"].identity,tests:out["source/test_original_custody.py"].identity,workflow:out["source/original-evidence-custody.yml"].identity,
  contract:out["contract.json"].identity,recipe:out["instantiation-recipe.json"].identity,templates,rendering:out["rendering-contract.json"].identity,expected_roles:out["full-role-expectations.json"].identity,
  fixed_producer:fixed,selected_kind:"native-full",limits:profile,required_parent:"682d49d01b369983335b0ed353319161e884b9f0",required_branch:null,exact_original_artifact:input.artifact,
  source_change_scope:["Zero helper/test bytes changed; all33 declarations and22 owned methods reused.","Workflow replaces only frozen FULL target/profile/context literals with explicit inert terminal placeholders.","128 entries/64MiB expanded/16MiB member/8MiB ZIP/128MiB backup/512MiB free/480+660s existing native-full profile; no generic cap increase.","All whole-archive, failed-custody, original-call, authority, privacy and per-file predicates remain in unchanged helper.","All current original metadata, actual controls, acquisition, runtime and fit remain null until genuine terminal binding."],
  full_source_context:{index:C.full_index,independent_source_review:C.full_peer,profile_findings:C.findings_pin,profile_correction:C.correction_pin},actual,
  historical_manifest:B["source-manifest.json"].identity
 };
 json("source-manifest.json",manifest,"complete current SOURCE manifest");
 const pairPaths=["source/original-evidence-custody.yml","templates/input.json","templates/request.json","templates/opaque-original-backup.json","templates/Root-review.json","templates/control-manifest.json","contract.json","instantiation-recipe.json","source-manifest.json"];
 const pairs=pairPaths.map(path=>pair(path,B[path].complete_utf8,out[path].complete_utf8));
 json("correspondence.json",{schema:"p196.frozen-full-original-custody.whole-forward-inverse.v1",direction:"current25-27 maintenance fixture binding to inert frozen native-full specialization",predecessor:predecessor,unchanged:[{path:"source/collect_native_zip.py",identity:out["source/collect_native_zip.py"].identity},{path:"source/test_original_custody.py",identity:out["source/test_original_custody.py"].identity}],workflow_exact_changes:mutationLog,pairs,pair_count:pairs.length,span_count:pairs.reduce((n,x)=>n+x.span_count,0),runtime_executed:false},"complete nine-pair forward/inverse");
 return {records:out,fixed,profile,ownership,priors,workflow_changes:mutationLog,token_table:tokenTable};
}
