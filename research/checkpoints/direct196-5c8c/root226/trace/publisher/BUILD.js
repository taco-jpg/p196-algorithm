function(I,H){
const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),compact=x=>JSON.stringify(x);
const oldP=JSON.parse(I.donorPlan),O=JSON.parse(I.outcome),C=JSON.parse(I.traceConfig),M=JSON.parse(I.consumption),diag=JSON.parse(I.diagnostics),cust=JSON.parse(I.donorCustody);
const diagPin=path=>{const xs=diag.records.filter(x=>x.path===path);if(xs.length!==1)throw Error("diagnostic "+path);return xs[0].original;};
const prefix="research/checkpoints/root972-hostede44680-evidence-publish1",workflow=".github/workflows/research-root972-hostede44680-evidence-publish1.yml";
const context="local_firstentry_646137_v2/contexts/e44680",envelope="p196-root972-hostede44680-"+O.run,controlRoot="trace_firstentry_e44680_v1";
const p=clone(oldP);
p.schema="P196_ROOT972_HOSTEDE44680_BLOB_PUBLICATION_PLAN_V1";
p.original_artifact={run:O.run,job:O.job,head:O.activation.commit,run_attempt:1,conclusion:"success",artifact:O.artifact.id,archive_bytes:O.artifact.bytes,archive_sha256:O.artifact.sha256,expected_file_count:null};
p.original={...p.original_artifact,target_source:O.source,target_module:O.module,expected_report:O.original_report,expected_object:{bytes:134320,sha256:null,git_blob:"287870b3297eace3d50ba4da9cb176489281ba53"},expected_completion:H.pin(I.completion),expected_consumption:H.pin(I.consumption),expected_ready:O.ready,expected_config:H.pin(I.traceConfig),expected_adapter:M.adapter,expected_guard:M.fresh_authority,original_status:"PASS_LOCAL_ALL_FOUR_GATES; byte custody only; no new execution or acceptance",terminal_log_already_acquired_by_root:true,terminal_log_refetch:false,outcome:H.pin(I.outcome)};
const stageNames=["compile","default_replay","imported_axiom_audit","full_literal_audit"],events=[6,0,12,6];
p.stages=stageNames.map((kind,i)=>{const suffix=kind==="default_replay"?"default_same_object_replay":kind,label="01_"+O.module+"_"+suffix;return{kind,label,log_path:"logs/"+label+".log",expected_log:diagPin("native_logs/"+label+".log"),expected_queries:events[i]};});
p.selections=[
{role:"report",unique_component_suffix:context+"/evidence/LEAN_VERIFICATION.json",expected:p.original.expected_report},
{role:"completion",unique_component_suffix:context+"/evidence/COMPLETION.json",expected:p.original.expected_completion},
{role:"source_consumption",unique_component_suffix:"local_first_entry_consumption/"+O.source+".json",expected:p.original.expected_consumption},
{role:"ready",unique_component_suffix:context+"/READY.json",expected:O.ready},
...p.stages.map(x=>({role:"stage_"+x.kind,unique_component_suffix:context+"/evidence/"+x.log_path,expected:x.expected_log})),
...["accepted_object","work_object"].map(role=>({role,unique_component_suffix:context+(role==="accepted_object"?"/evidence/":"/work/")+"objects/P196/Direct196Overflow/EighthBoundaryTrace.olean",expected:p.original.expected_object,sha256_binding:"RECOVER_ONLY_FROM_THE_EXACT_COMPLETE_ORIGINAL_REPORT_BEFORE_PUBLICATION"})),
...[
["original_preflight_process","pure_original_preflight/PROCESS_RESULT.json"],
["copied_preflight_process","pure_copied_provider_preflight/PROCESS_RESULT.json"],
["native_observation","NATIVE_OBSERVATION.json"],
["native_process","native_entry/PROCESS_RESULT.json"]
].map(([role,path])=>({role,unique_component_suffix:envelope+"/"+path,expected:diagPin(path)}))
];
p.auxiliary_verification=[
{role:"config",unique_component_suffix:controlRoot+"/CONFIG.local.json",expected:p.original.expected_config},
{role:"adapter",unique_component_suffix:controlRoot+"/controls/local_copied_provider.py",expected:p.original.expected_adapter},
{role:"guard",unique_component_suffix:controlRoot+"/"+C.fresh_authority.path,expected:p.original.expected_guard},
...["source","audit","imported_axiom","plan","target"].map(role=>({role,unique_component_suffix:controlRoot+"/"+C.inputs[role].path,expected:C.inputs[role].pin})),
...[
["preparation_observation","PREPARATION_OBSERVATION.json"],
["native_dispatch","NATIVE_DISPATCH_ONCE.json"],
["original_preflight_stderr","pure_original_preflight/STDERR.txt"]
].map(([role,path])=>({role,unique_component_suffix:envelope+"/"+path,expected:diagPin(path)})),
{role:"copied_preflight_stderr",unique_component_suffix:envelope+"/pure_copied_provider_preflight/STDERR.txt",expected:null,qualification:"This fixed auxiliary member is not among the original23 diagnostic carriers. Its original bytes are authenticated by the exact whole archive digest and fixed unique suffix, hashed into the manifest, and required to contain the original8-test PASS transcript before any POST. No standalone pin is guessed; this member is never an additional publication role."}
];
p.reuse.successful_high45={controller:H.pin(I.donorScript),plan:H.pin(I.donorPlan),workflow:H.pin(I.donorWorkflow),complete_author_packet:H.pin(I.donorPacket),distinct_peer:H.pin(I.donorPeerReport),actual_custody:H.pin(I.donorCustody),actual_run:cust.publication_run,actual_job:cust.publication_job,manifest:cust.original_manifest,qualification:"Direct actually successful donor. Its384-entry validation,14 fixed output roles,15-POST cap, original report-derived object SHA, metadata joins, non-executing archive transport and immutable-blob writer remain in scope."};
p.control={...p.control,prefix,workflow,only_added_activation:prefix+"/ACTIVATE.json"};
p.storage.original_archive="archive/HOSTEDE44680_VERIFIED_ORIGINAL.zip";
p.qualification="Disabled exact successor of the actually successful High45 publisher. One fixed original Trace artifact,14 fixed roles,12 auxiliary verification members, complete report-derived object SHA and original source/context/stage links. Root already acquired the original job log once; this author makes no artifact or job-log request. One auxiliary8-test transcript has no prepublished standalone pin and is authenticated by the whole archive plus fixed unique path and transcript checks; it is never posted separately. No Lean/provider/test replay or new acceptance.";
p.object_sha256_binding={...p.object_sha256_binding,report:p.original.expected_report,known_object_anchor:p.original.expected_object,original_member:"objects/P196/Direct196Overflow/EighthBoundaryTrace.olean",required_fields:["component_accepted=true","logical_git_blob=287870b3297eace3d50ba4da9cb176489281ba53","bytes=134320","sha256 is 64 lowercase hex"]};
p.original_context={...p.original_context,ordered_native_events:[6,0,12,6]};
p.diagnostic_custody=H.pin(I.diagnostics);
delete p.archive_entry_bound_change;
p.archive_entry_bound_retention={donor_bound:384,selected_bound:384,donor_actual_members:311,donor_metadata_inputs:111,selected_metadata_inputs:113,actual_trace_member_count:"UNKNOWN_UNTIL_SINGLE_SELECTED_ARCHIVE_READ",qualification:"The direct successful High45 operational and declared384-entry limits are retained literally. Original Trace cardinality is not inferred from the donor. Other32MiB total/16MiB member limits, path/mode checks and15-POST bound remain literal."};
p.original_imported_audit_custody=O.joined_imported_audit;
const plan=J(p),planPin=H.pin(plan);
let script=I.donorScript,edits=[];
function edit(label,from,to,requiredCount){const offsets=[];let i=0;while((i=script.indexOf(from,i))!==-1){offsets.push(i);i+=from.length;}if(!offsets.length||(requiredCount!==undefined&&offsets.length!==requiredCount))throw Error("edit "+label+" count "+offsets.length);let shift=0;const toOffsets=offsets.map(x=>{const y=x+shift;shift+=to.length-from.length;return y;});for(const x of [...offsets].reverse())script=script.slice(0,x)+to+script.slice(x+from.length);edits.push({label,from,to,from_offsets:offsets,to_offsets:toOffsets});}
function line(name,to){const m=script.match(new RegExp("^"+name+"=.*$","m"));if(!m)throw Error("line "+name);edit(name,m[0],name+"="+to,1);}
line("RUN",String(O.run));line("JOB",String(O.job));line("HEAD",compact(O.activation.commit));line("ARTIFACT",String(O.artifact.id));line("SIZE",String(O.artifact.bytes));line("DIGEST",compact(O.artifact.sha256));line("SOURCE",compact(O.source));line("MODULE",compact(O.module));line("PACKET",compact(prefix));line("WORKFLOW",compact(workflow));line("PLAN_PIN",compact(planPin));line("ORIGINAL","json.loads("+compact(compact(p.original_artifact))+")");line("SELECTORS",compact(p.selections.map(x=>[x.role,x.unique_component_suffix])));line("STAGE_LOGS",compact(p.stages));
edit("description","successfulHigh45","successfulTrace",1);
edit("direct donor description","The successful 646 donor remains unchanged.","The successful High45 donor remains unchanged.",1);
edit("upper role/schema/filename labels","HOSTED45BBB6","HOSTEDE44680");
edit("activation status","FIXED_45BBB6","FIXED_E44680",1);
edit("controlled log prefix","P196_BLOB45BBB_","P196_BLOBE44680_",1);
edit("remaining hosted prefix","hosted45bbb6","hostede44680");
edit("object module paths","BHighCarryShortBlock","EighthBoundaryTrace");
edit("fixed object size",'"bytes":711704','"bytes":134320',1);
edit("fixed original object anchor","09f1976fafd1f3c7ad1b03e920964363f3693efc","287870b3297eace3d50ba4da9cb176489281ba53",1);
edit("exact original target label",'config["target"]=="45bbb6"','config["target"]=="e44680"',1);
edit("original event counts","[1,2,1]","[6,12,6]",2);
edit("literal declaration count",'target["literal_declarations"]==1','target["literal_declarations"]==6',1);
const scriptPin=H.pin(script);
let wf=I.donorWorkflow,workflowEdits=[];
function wfEdit(from,to){const before=wf;if(!wf.includes(from))throw Error("workflow edit "+from);wf=wf.split(from).join(to);workflowEdits.push([from,to]);}
wfEdit(compact(H.pin(I.donorScript)),compact(scriptPin));
wfEdit(H.pin(I.donorScript).git_blob,scriptPin.git_blob);
wfEdit("hosted45bbb6","hostede44680");
wfEdit("originalHigh45","originalTrace");
const workflowPin=H.pin(wf);
const activation={schema:"P196_ROOT972_HOSTEDE44680_BLOB_PUBLICATION_ACTIVATION_V1",status:"DISABLED_NOT_ACTIVATED",script:scriptPin,workflow:workflowPin,plan:planPin,independent_peer:null,expected_parent:null,original_artifact:p.original_artifact,write_policy:p.write_policy,io_policy:p.io_policy};
const activationText=J(activation),contract={schema:"p196.trace-copy-only-publication-stage-contract.v1",status:"DISABLED_DISTINCT_PEER_AND_ROOT_ACTIVATION_REQUIRED",stage_files:[{path:prefix+"/PUBLISH.py",pin:scriptPin,mode:"100644"},{path:prefix+"/PLAN.json",pin:planPin,mode:"100644"},{path:workflow,pin:workflowPin,mode:"100644"}],activation_template:H.pin(activationText),activation:{only_added_path:prefix+"/ACTIVATE.json",exact_sole_parent_required:true,event_before_equals_parent:true,first_run_number:1,run_attempt:1,required_peer_status:"PASS_HOSTEDE44680_BOUNDED_BLOB_PUBLICATION_REVIEW",required_active_status:"ROOT_AUTHORIZED_FIXED_E44680_EVIDENCE_BLOB_WRITES"},scope:p.io_policy,archive_entry_cap:p.archive_entry_bound_retention,qualification:"width_peer authored the exact successor; Root owns independent whole-control review, staging and activation. No source/test/provider/native replay or author artifact/job-log request."};
const delta={schema:"p196.trace-copy-only-publisher-exact-delta.v1",controller:{from:H.pin(I.donorScript),to:scriptPin,edits},workflow:{from:H.pin(I.donorWorkflow),to:workflowPin,substitutions:workflowEdits},plan:{from:H.pin(I.donorPlan),to:planPin,qualification:"Exact original Trace identities,paths,6/0/12/6 events and known context supplied by the immutable original outcome,consumption and diagnostics. Same4 providers/11 files. One unknown auxiliary transcript pin is explicit; archive validation and its original8-test semantic check are unchanged."},operational_scope_unchanged:["384 entry cap","14 fixed original roles","at most15 POSTs","one original archive acquisition","no job-log requests","no Lean/provider/test/runtime execution","no refs/commits/trees/workflows writes","all member hashes and links before POST","unknown outcome stops without retry"],source_only:true};
return{plan,script,workflow:wf,activation:activationText,contract:J(contract),delta:J(delta)};
}