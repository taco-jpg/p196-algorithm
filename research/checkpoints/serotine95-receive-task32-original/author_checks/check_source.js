function receiverBlocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}


function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function same(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
function jsonBytes(x){return JSON.stringify(stable(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}

function sourceChecks(files, prior, H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true});
 const plan=JSON.parse(files["RECEIVE_PLAN.json"]),contract=JSON.parse(files["REVIEW_CONTRACT.json"]),delta=JSON.parse(files["CONTROL_DELTA.json"]),fn=JSON.parse(files["FUNCTION_BINDINGS.json"]),manifest=JSON.parse(files["CURRENT_FILE_MANIFEST.json"]),intent=JSON.parse(files["ACTIVATION_INTENT.json"]),code=files["receive_originals.py"];
 ck("exact seventeen-file inactive core",Object.keys(files).length===17);
 ck("manifest exact other sixteen files",manifest.file_count===16&&same(Object.keys(manifest.files).sort(),Object.keys(files).filter(n=>n!=="CURRENT_FILE_MANIFEST.json").sort()));
 for(const [name,pin]of Object.entries(manifest.files))ck("whole manifest pin "+name,same(H(files[name]),pin));
 ck("seven runtime input pins",Object.keys(plan.input_pins).length===7);
 for(const [name,pin]of Object.entries(plan.input_pins))ck("whole runtime input pin "+name,same(H(files[name]),pin));
 for(const [key,value]of Object.entries({schema:"p196-one-bundle-task32-receiver-plan-v1",status:"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING",repository:"taco-jpg/p196-algorithm",branch:"research/serotine95-affine-nine-consumers-r1-native-20261224",source_author:"Native117 /root/native117_retry",owner:"Root95",selected_module_count:1,full_endpoint_count:1,selected_member_count:10,group_count:1,original_download_limit:1,per_original_download_limit:1,automatic_retry:false,forbidden_ref_mutation:true,native_processes:0,accepted_proof_replays:0}))ck("current plan "+key,same(plan[key],value));
 for(const field of ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])ck("inactive binding "+field,plan[field]===null);
 ck("only current module order",same(plan.module_order,["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"]));
 ck("exact receiver prefix constant",code.includes('PREFIX = "research/checkpoints/serotine95-receive-task32-original"'));
 ck("exact original IDs",code.includes("ORIGINAL_IDS = ((52250630316, 18031786794),)"));
 ck("plan schema asserted by actual reader",code.includes('config["schema"] == "'+plan.schema+'"'));
 ck("frozen activation status asserted",code.includes('config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE"'));
 ck("report schema asserted by actual reader",contract.report_schema==="p196-one-bundle-task32-receiver-control-review-v1"&&code.includes('report["schema"] == "'+contract.report_schema+'"'));
 ck("batch schema agrees with publisher",plan.batch_schema==="p196-verified-one-original-task32-bundle-batch-v1"&&code.includes('"schema": "'+plan.batch_schema+'"'));
 ck("one-endpoint sum guard",code.includes('sum(len(p["endpoints"]) for case in cases for p in case["providers"]) == 1'));
 ck("one-endpoint plan guard",code.includes('config["full_endpoint_count"] == 1'));
 ck("author excluded from current controls",code.includes('report["reviewer"] != "Native117 /root/native117_retry"'));
 ck("distinct reviewers remain required",code.includes('require(len(reviewers) == 2')&&contract.two_distinct_non_author_reviewers_required===true);
 ck("validator full bytes",files["validate_originals.py"]===prior.validator&&H(prior.validator).bytes===14690&&H(prior.validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 ck("original native stage literal",files["NativeGate.stage.py.txt"]===prior.stage&&H(prior.stage).bytes===5290&&H(prior.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 for(const [field,name]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck("complete current contract "+field,same(contract[field],H(files[name])));
 ck("prepared plan workflow pin",same(plan.workflow_pin,H(files["workflow_candidate.yml.txt"])));
 ck("all current controls pending",contract.status==="AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING"&&intent.ready_to_activate===false&&intent.current_source_commit===null);
 ck("approved inactive parent",plan.prepared_input_parent==="e6cb43efbe2b8d7cb680ce05884324ed6953cc7a"&&plan.last_known_inactive_parent===plan.prepared_input_parent&&intent.prepared_parent===plan.prepared_input_parent);
 ck("actual workflow candidate destination",plan.workflow_path===".github/workflows/research-serotine95-receive-task32.yml"&&intent.workflow_destination===plan.workflow_path);
 ck("prior Task16 receiver and native gate forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task16-binary.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 ck("contract same forbidden workflow set",same(contract.forbidden_active_workflows,plan.forbidden_active_workflows));
 function apply(text,frames,inverse){for(const f of inverse?[...frames].reverse():frames){const from=inverse?f.after:f.before,to=inverse?f.before:f.after;ck((inverse?"inverse ":"forward ")+from,text.split(from).length-1===f.count);text=text.split(from).join(to);}return text;}
 ck("fourteen program frames",delta.receiver.replacements.length===14);
 ck("two workflow frames",delta.workflow.replacements.length===2);
 ck("whole receiver forward",apply(prior.receiver,delta.receiver.replacements,false)===code);
 ck("whole receiver inverse",apply(code,delta.receiver.replacements,true)===prior.receiver);
 ck("whole workflow forward",apply(prior.workflow,delta.workflow.replacements,false)===files["workflow_candidate.yml.txt"]);
 ck("whole workflow inverse",apply(files["workflow_candidate.yml.txt"],delta.workflow.replacements,true)===prior.workflow);
 const before=receiverBlocks(prior.receiver),after=receiverBlocks(code);
 ck("all twenty-six callable blocks",same(Object.keys(before),Object.keys(after))&&Object.keys(after).length===26);
 ck("twenty-two literal callable blocks",Object.keys(after).filter(n=>before[n]===after[n]).length===22);
 ck("exact four changed callable blocks",same(Object.keys(after).filter(n=>before[n]!==after[n]),["review_gate","publish_group","publish_batch","main"]));
 for(const row of fn.receiver_blocks){ck("current complete callable pin "+row.name,same(H(after[row.name]),row.current)&&same(H(before[row.name]),row.baseline));ck("callable literal flag "+row.name,row.literal===(after[row.name]===before[row.name]));}
 for(const n of ["api","verify_original_metadata","receive","publish_files","tree_lookup","relative","bounded_read","copy_bounded","NoRedirect"])ck("preserved critical protocol "+n,before[n]===after[n]);
 ck("two original per-provider receipt multipliers",(code.match(/"original_stage_receipts": 3 \* len\(verified\)/g)||[]).length===2);
 ck("original batch receipt count three",code.includes('"original_stage_receipts": 3,\n        "received_original_requests": 1'));
 ck("single original archive acquisition",(code.match(/with api\("actions\/artifacts\/" \+ str\(original\["artifact_id"\]\) \+ "\/zip", original_redirect=True\)/g)||[]).length===1);
 ck("literal git-only subprocess commands",!/\b(?:lean|lean4checker|lake)\b/.test(code.match(/subprocess[^\n]+/g).join("\n")));
 const six=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"],old=JSON.parse(prior.prepared_plan),frozen=JSON.parse(prior.frozen_plan),omit=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!six.includes(k)));
 ck("baseline actual frozen normalization only six fields",same(omit(old),omit(frozen))&&same(delta.baseline_reference_normalization.fields,six.map(field=>({field,before:frozen[field],after:old[field]}))));
 ck("exact six future activation fields",same(intent.activation_fields,six));
 ck("no retention or native authority invented",intent.provider_retention_performed===false&&intent.historical_provider_count===123&&intent.prospective_provider_count===124&&intent.native_processes===0&&intent.accepted_proof_replays===0&&intent.archive_requests_by_author===0&&intent.opaque_body_reads===0&&intent.ref_mutations===0&&intent.workflow_mutations===0);
 return checks;
}

function dataChecks(files, external, H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true});
 const P=JSON.parse(files["RECEIVE_PLAN.json"]),A=JSON.parse(files["INPUT_AUTHORITY.json"]),R=JSON.parse(external.result),X=R.accepted_authority[0],U=JSON.parse(external.union),S=JSON.parse(external.scope),I=JSON.parse(external.actual_input),B=JSON.parse(files["STAGE_RECORD_BINDINGS.json"]);
 const c=JSON.parse(files[P.cases[0].path]),p=c.providers[0],module="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming",short="OneSixFourteenEightIncoming.lean.txt";
 const source=files["cases/"+c.case_id+"/sources/"+short],audit=files["cases/"+c.case_id+"/audits/"+short],api=extractNative119(source,audit,module);
 ck("formal valid partial result182",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.transcript_valid===true&&R.checks_passed===182&&R.checks_failed===0);
 ck("only one accepted module and endpoint",R.accepted_module_count===1&&R.accepted_endpoint_count===1&&same(R.partition.accepted,[module])&&R.accepted.length===1);
 ck("Task33 failed and excluded",same(R.partition.failed,["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"])&&same(R.partition.unattempted,[])&&same(R.partition.incomplete_unaccepted,[]));
 ck("original partition retained whole",same(c.original_partition,R.partition)&&c.full_cohort_acceptance_present===false);
 ck("original accepted record retained whole",same(c.original_accepted_records,R.accepted)&&same(p.accepted_record,R.accepted[0])&&same(p.accepted_record,X.accepted_record));
 ck("original current identity",same(Object.fromEntries(["run_id","job_id","run_attempt","head"].map(k=>[k,c.original[k]])),{run_id:52250630316,job_id:161580831138,run_attempt:1,head:"3f4971c46d21b8cf03f12e12a305b7d13290c2de"}));
 ck("one case current path and pin",c.case_id==="run-52250630316"&&P.cases.length===1&&P.cases[0].path==="cases/run-52250630316/CASE.json"&&same(P.cases[0].pin,H(files[P.cases[0].path])));
 ck("outer ZIP exact",c.original.artifact_id===18031786794&&c.original.zip_bytes===8910610&&c.original.zip_sha256==="2e273a61effd0e86916edee3dd2026144eb3b072a0578d0c02f4033e6a3cc7a2");
 ck("inner tar.gz exact",c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&c.original.tar_bytes===8928683&&c.original.tar_sha256==="ec26cf78e1a7548549183b5489ec9a71650462887683ec985d73266e127af70b");
 const artifact=JSON.parse(external.artifact_metadata).artifacts.find(x=>x.id===c.original.artifact_id);
 ck("complete saved artifact metadata",same(A.artifact_metadata,artifact)&&artifact.name===c.original.artifact_name&&artifact.size_in_bytes===c.original.zip_bytes&&artifact.digest==="sha256:"+c.original.zip_sha256&&artifact.workflow_run.head_sha===c.original.head&&artifact.workflow_run.id===c.original.run_id&&artifact.expired===false);
 ck("saved original metadata run/job identity",I.originalMetadata.run.id===c.original.run_id&&I.originalMetadata.run.head_sha===c.original.head&&I.originalMetadata.run.run_attempt===1&&I.originalMetadata.job.id===c.original.job_id&&I.originalMetadata.job.run_id===c.original.run_id);
 ck("original run and job terminal failure retained",c.original_conclusion==="failure"&&I.originalMetadata.run.status==="completed"&&I.originalMetadata.run.conclusion==="failure"&&I.originalMetadata.job.status==="completed"&&I.originalMetadata.job.conclusion==="failure");
 ck("no original log body in input",I.log===null);
 ck("entire frozen scope bytes and pin",files["cases/"+c.case_id+"/ORIGINAL_SCOPE.json"]===external.scope&&same(c.original_scope_pin,H(external.scope)));
 ck("entire frozen scope object",same(c.original_scope,S)&&same(S,I.scope));
 ck("original two-target source order",S.targets.length===2&&S.targets[0].module===module&&S.targets[1].module===R.partition.failed[0]);
 ck("full original scope counts",S.old_module_count===123&&S.new_module_count===2&&S.new_endpoint_count===5&&S.new_native_stages===6);
 ck("exact original executable source",c.original_source_packet_commit===R.source_core&&R.source_core==="100db472c581e41edc1a23532cfb64fbcde7970c"&&S.source_commit===R.source_core);
 ck("actual producer controller body",same(H(external.controller),X.source_controller_pin)&&same(A.source_packet.commit,R.source_core));
 ck("dependency context complete hash retained",c.dependency_context_sha256==="b09c4149958a012d0bc33f3d575dd42f8475d4e165a3c087cb801fcc4aa270aa"&&c.dependency_context_sha256===p.accepted_record.dependency_context_sha256);
 ck("complete historical object map",c.original_old_module_count===123&&Object.keys(c.expected_old_objects).length===123&&same(c.expected_old_objects,R.complete_expected_old_objects));
 ck("complete retained union123 identity",U.provider_count===123&&U.providers.length===123&&same(H(external.union),R.provider_union_pin));
 for(const r of U.providers)ck("exact old object "+r.module,same(c.expected_old_objects[r.module],{bytes:r.object.bytes,sha256:r.object.sha256}));
 ck("Task32 not already retained",!U.providers.some(r=>r.module===module)&&!(module in c.expected_old_objects));
 ck("complete accepted source",source===external.source&&same(p.source,H(source))&&same(p.source_authority,X.source_origin));
 ck("complete original imported audit",audit===external.audit&&same(p.audit,H(audit))&&same(p.audit_authority,X.audit_origin));
 ck("exact original object",same(p.object,{bytes:1272328,sha256:"22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb"})&&same(p.object,X.object));
 ck("exact provider index/order/member scope",c.providers.length===1&&p.module===module&&p.original_target_index===1&&c.selected_member_count===10);
 ck("no canonical authority invented",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&!p.accepted_record.canonical_verifier_invoked&&!p.accepted_record.ledger_written);
 ck("complete full type inventory",same(p.full_type,X.full_type_inventory)&&same(p.endpoints,p.full_type.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete source and audit "+key,same(api[key],p.full_type[key]));
 ck("one endpoint nine ordered callers",api.public_names.length===1&&api.example_count===1&&api.explicit_argument_counts[api.public_names[0]]===9&&same(api.calls[api.public_names[0]],{endpoint:api.public_names[0],args:api.argument_order[api.public_names[0]]}));
 const genuine=JSON.parse(external.genuine);
 ck("complete original genuine source binding",same(genuine.full_public_types,p.full_type.full_public_types)&&same(genuine.full_expanded_types,p.full_type.full_expanded_types)&&genuine.reviewed_commit===p.source_authority.commit&&genuine.checks_failed===0);
 ck("source direct imports exact",same(p.imports,[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
 for(const m of p.imports){const r=U.providers.find(x=>x.module===m);ck("direct accepted source/object "+m,!!r&&same(p.direct_dependency_pins[m],{source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256}}));}
 ck("only selected direct dependencies",same(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
 const modulePath=module.replaceAll(".","/"),expectedPaths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+module+"/audit.lean.txt",accepted_record:"accepted-modules/"+module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 ck("all seven selected original member paths",same(p.member_paths,expectedPaths));
 ck("all three shared original member paths",same(c.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ck("saved original records omit only marker-level name",same(p.saved_stage_records,X.original_stage_records.map(r=>Object.fromEntries(Object.entries(r).filter(([k])=>k!=="name")))));
 const srcMap=Object.fromEntries(S.targets.map(t=>[t.module,t.source_sha256])),before=Object.fromEntries(S.targets.map(t=>[t.module,null])),after={...before,[module]:p.object},kinds=["compile","replay","audit"];
 let known=p.source.bytes+p.audit.bytes+p.object.bytes+H(jsonBytes(p.accepted_record)).bytes;
 for(let i=0;i<3;i++){
   const s=p.saved_stage_records[i],r=p.accepted_record.stage_receipts[i],b=X.original_stage_record_bindings[i],pin=H(jsonBytes(s));known+=pin.bytes;
   ck("serialized original receipt "+kinds[i],pin.sha256===r.sha256&&r.status==="PASS"&&r.name==="01-"+kinds[i]);
   ck("whole recorded receipt pin "+kinds[i],same(B.serialized_record_pins[i],{name:r.name,...pin,status:"PASS"}));
   ck("formal parser receipt binding "+kinds[i],b.checks_passed===true&&b.status==="PASS"&&b.receipt_sha256===r.sha256);
   ck("original successful same module stage "+kinds[i],s.module===module&&s.kind===kinds[i]&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
   ck("complete original source maps "+kinds[i],same(s.source_hashes_before,srcMap)&&same(s.source_hashes_after,srcMap));
   ck("original same-object maps "+kinds[i],same(s.object_hashes_before,i===0?before:after)&&same(s.object_hashes_after,after));
   ck("original direct object map "+kinds[i],same(s.direct_dependency_bindings,Object.fromEntries(p.imports.map(m=>[m,p.direct_dependency_pins[m].object]))));
   ck("original context and resource limits "+kinds[i],s.dependency_context_sha256===c.dependency_context_sha256&&s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1);
   ck("original bounded clocks "+kinds[i],s.elapsed_seconds>=0&&s.elapsed_seconds<=1200&&s.aggregate_wall_seconds>=0&&s.aggregate_wall_seconds<=1200);
   ck("original one-thread environment "+kinds[i],s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.environment.LC_ALL==="C");
   ck("strict original command "+kinds[i],kinds[i]==="replay"?same(s.command,[p.accepted_record.checker.path,"-v",module]):same(s.command.slice(1,5),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 }
 ck("all saved receipt bindings complete",same(B.bindings,X.original_stage_record_bindings)&&same(B.accepted_receipts,p.accepted_record.stage_receipts)&&B.serialized_record_pins.length===3);
 ck("all recorded axiom sets allowed",Object.keys(p.accepted_record.observed_axioms).length===1&&Object.values(p.accepted_record.observed_axioms).every(v=>v.length===new Set(v).size&&v.every(a=>["Classical.choice","Quot.sound","propext"].includes(a))));
 ck("all original strict flags",same(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 ck("original official runtime pins",c.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&c.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("exact object cap",c.limits.max_object_bytes===1272328);
 ck("exact ZIP and inner caps",c.limits.max_zip_bytes===8910610&&c.limits.max_tar_gzip_bytes===8928683&&c.limits.max_zip_uncompressed_bytes===8928683);
 ck("exact selected-total cap",known===1296808&&c.limits.max_selected_total_bytes===known+3*1048576&&c.limits.max_selected_total_bytes===4442536);
 ck("generic limits preserved",c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_metadata_bytes===1048576&&c.limits.max_zip_members===32&&c.limits.max_tar_members===4096);
 ck("current Root-owned unspent archive latch",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&same(c.archive_latch,A.archive_latch));
 ck("current documentary evidence names exact result and artifact",c.archive_latch.evidence.includes("e6cb43efbe2b8d7cb680ce05884324ed6953cc7a")&&c.archive_latch.evidence.includes("artifact18031786794"));
 ck("original log and parser closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
 ck("no preparation native or original work",A.native_processes===0&&A.accepted_proof_replays===0&&A.original_archive_requests===0&&A.original_endpoint_requests_by_author===0&&A.original_parser_invocations===0&&A.source_author_original_log_reads===0&&A.ref_mutations===0);
 ck("retained123 only prospective124",A.old_module_count===123&&A.prospective_import_provider_count===124);
 return checks;
}
function checkTask32Receiver(files,prior,external,H){
 const checks=[...sourceChecks(files,prior,H),...dataChecks(files,external,H)],failed=checks.filter(x=>!x.pass);
 return{schema:"p196-task32-receiver-author-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,
 selected_module_count:1,full_endpoint_count:1,selected_member_count:10,historical_provider_count:123,prospective_provider_count:124,
 original_requests:0,original_parser_invocations:0,archive_requests:0,native_processes:0,accepted_proof_replays:0,opaque_body_reads:0,ref_mutations:0,
 qualification:"Pure JS source/data checks only. The receiver, Python validator, original parser, Lean and official proof checker were not invoked."};
}
if(typeof module!=="undefined")module.exports={checkTask32Receiver};
