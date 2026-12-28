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


function checkTask33Receiver(files,prior,external,H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true});
 const plan=JSON.parse(files["RECEIVE_PLAN.json"]),contract=JSON.parse(files["REVIEW_CONTRACT.json"]),delta=JSON.parse(files["CONTROL_DELTA.json"]),fn=JSON.parse(files["FUNCTION_BINDINGS.json"]),intent=JSON.parse(files["ACTIVATION_INTENT.json"]),manifest=JSON.parse(files["CURRENT_FILE_MANIFEST.json"]);
 const A=JSON.parse(files["INPUT_AUTHORITY.json"]),B=JSON.parse(files["STAGE_RECORD_BINDINGS.json"]),C=JSON.parse(files[plan.cases[0].path]),p=C.providers[0],code=files["receive_originals.py"];
 const R=JSON.parse(external.result),AA=JSON.parse(external.accepted),X=AA[0],U=JSON.parse(external.union),S=JSON.parse(external.scope),I=JSON.parse(external.actual_input),G=JSON.parse(external.genuine);
 const module="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction",short="OneSixFourteenEightReturnObstruction.lean.txt";
 const source=files["cases/"+C.case_id+"/sources/"+short],audit=files["cases/"+C.case_id+"/audits/"+short],api=extractNative119(source,audit,module);
 ck("exact eighteen-file inactive source core",Object.keys(files).length===18);
 ck("manifest exact seventeen other files",manifest.file_count===17&&same(Object.keys(manifest.files).sort(),Object.keys(files).filter(n=>n!=="CURRENT_FILE_MANIFEST.json").sort()));
 for(const [n,pin]of Object.entries(manifest.files))ck("manifest complete pin "+n,same(H(files[n]),pin));
 ck("exact eight runtime inputs",Object.keys(plan.input_pins).length===8);
 for(const [n,pin]of Object.entries(plan.input_pins))ck("runtime complete pin "+n,same(H(files[n]),pin));
 for(const [k,v]of Object.entries({schema:"p196-one-bundle-task33-receiver-plan-v1",status:"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING",repository:"taco-jpg/p196-algorithm",branch:"research/serotine95-affine-nine-consumers-r1-native-20261224",source_author:"V1 /root/v1_minimal_review",owner:"Root95",selected_module_count:1,full_endpoint_count:4,selected_member_count:10,group_count:1,original_download_limit:1,per_original_download_limit:1,automatic_retry:false,forbidden_ref_mutation:true,native_processes:0,accepted_proof_replays:0}))ck("current plan "+k,same(plan[k],v));
 for(const k of ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])ck("inactive unbound "+k,plan[k]===null);
 ck("exact current module order",same(plan.module_order,[module]));
 ck("actual receiver prefix",code.includes('PREFIX = "research/checkpoints/serotine95-receive-task33-original"'));
 ck("actual original IDs",code.includes("ORIGINAL_IDS = ((52270398887, 18038643782),)"));
 ck("actual plan reader schema",code.includes('config["schema"] == "'+plan.schema+'"'));
 ck("actual report reader schema",contract.report_schema==="p196-one-bundle-task33-receiver-control-review-v1"&&code.includes('report["schema"] == "'+contract.report_schema+'"'));
 ck("actual batch writer schema",plan.batch_schema==="p196-verified-one-original-task33-bundle-batch-v1"&&code.includes('"schema": "'+plan.batch_schema+'"'));
 ck("four-endpoint reader sums",code.includes('config["full_endpoint_count"] == 4')&&code.includes('sum(len(p["endpoints"]) for case in cases for p in case["providers"]) == 4'));
 ck("exact two distinct non-author controls",code.includes('report["reviewer"] != "V1 /root/v1_minimal_review"')&&code.includes('require(len(reviewers) == 2')&&contract.two_distinct_non_author_reviewers_required===true);
 ck("frozen-only activation",code.includes('config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE"')&&intent.ready_to_activate===false);
 const six=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"];
 ck("only six activation fields literal",same(intent.activation_fields,six)&&code.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ck("actual inactive parent",plan.prepared_input_parent==="8ad092ac887f074ac67b2ac5408bb18bb44848a8"&&plan.last_known_inactive_parent===plan.prepared_input_parent&&intent.prepared_parent===plan.prepared_input_parent&&intent.prepared_parent_tree==="418f0215fe22268cfa32144c39914c508a70158b");
 ck("current workflow path",plan.workflow_path===".github/workflows/research-serotine95-receive-task33.yml"&&intent.workflow_destination===plan.workflow_path);
 const oldPlan=JSON.parse(prior.plan);
 ck("all baseline forbidden workflows retained",same(plan.forbidden_active_workflows,[...oldPlan.forbidden_active_workflows,".github/workflows/research-serotine95-receive-task32.yml"]));
 ck("current contract forbidden set",same(contract.forbidden_active_workflows,plan.forbidden_active_workflows));
 ck("native and old Task32 receiver forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task32.yml"));
 for(const [k,n]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck("contract whole "+k,same(contract[k],H(files[n])));
 ck("workflow plan pin",same(plan.workflow_pin,H(files["workflow_candidate.yml.txt"])));
 ck("validator14690 literal",files["validate_originals.py"]===prior.validator&&H(prior.validator).bytes===14690&&H(prior.validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 ck("strict native stage5290 literal",files["NativeGate.stage.py.txt"]===prior.stage&&H(prior.stage).bytes===5290&&H(prior.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 const controllerStage=external.controller.slice(external.controller.indexOf("    def stage("),external.controller.indexOf("    def accept(",external.controller.indexOf("    def stage(")));
 ck("stage donor controller contains complete literal method",external.controller.includes(files["NativeGate.stage.py.txt"]));
 ck("strict stage has no current invocation",!code.includes("NativeGate(")&&!code.includes("lean4checker"));
 function apply(text,frames,inverse){for(const f of inverse?[...frames].reverse():frames){const from=inverse?f.after:f.before,to=inverse?f.before:f.after;ck((inverse?"inverse ":"forward ")+from,text.split(from).length-1===f.count);text=text.split(from).join(to);}return text;}
 ck("exact fourteen receiver frames",delta.receiver.replacements.length===14);
 ck("exact two workflow frames",delta.workflow.replacements.length===2);
 ck("whole receiver forward",apply(prior.receiver,delta.receiver.replacements,false)===code);
 ck("whole receiver inverse",apply(code,delta.receiver.replacements,true)===prior.receiver);
 ck("whole workflow forward",apply(prior.workflow,delta.workflow.replacements,false)===files["workflow_candidate.yml.txt"]);
 ck("whole workflow inverse",apply(files["workflow_candidate.yml.txt"],delta.workflow.replacements,true)===prior.workflow);
 const before=receiverBlocks(prior.receiver),after=receiverBlocks(code),names=Object.keys(before);
 ck("same26 callable boundaries",same(names,Object.keys(after))&&names.length===26&&fn.receiver_block_count===26);
 ck("exact22 literal blocks",names.filter(n=>before[n]===after[n]).length===22);
 ck("four exact changed blocks",same(names.filter(n=>before[n]!==after[n]),["review_gate","publish_group","publish_batch","main"]));
 for(const row of fn.receiver_blocks){ck("whole block pins "+row.name,same(H(before[row.name]),row.baseline)&&same(H(after[row.name]),row.current));ck("literal block flag "+row.name,row.literal===(before[row.name]===after[row.name]));}
 for(const n of ["api","verify_original_metadata","receive","publish_files","tree_lookup","relative","bounded_read","copy_bounded","NoRedirect"])ck("critical protocol literal "+n,before[n]===after[n]);
 ck("both per-provider receipts remain3",(code.match(/"original_stage_receipts": 3 \* len\(verified\)/g)||[]).length===2);
 ck("batch receipt total remains3",code.includes('"original_stage_receipts": 3,\n        "received_original_requests": 1'));
 ck("sole artifact acquisition call",(code.match(/with api\("actions\/artifacts\/" \+ str\(original\["artifact_id"\]\) \+ "\/zip", original_redirect=True\)/g)||[]).length===1);
 ck("subprocesses remain Git only",!/\b(?:lean|lean4checker|lake)\b/.test((code.match(/subprocess[^\n]+/g)||[]).join("\n")));
 ck("current workflow only current packet",!files["workflow_candidate.yml.txt"].includes("task32")&&files["workflow_candidate.yml.txt"].includes("serotine95-receive-task33-original/receive_originals.py receive"));
 ck("current source-only state",contract.reviewed_source_commit===null&&intent.current_source_commit===null&&!intent.provider_retention_performed&&!intent.ready_to_activate);
 ck("saved current full native result",R.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&R.transcript_valid===true&&R.checks_passed===150&&R.checks_failed===0);
 ck("only accepted Task33 four endpoints",R.accepted_module_count===1&&R.accepted_endpoint_count===4&&R.native_stage_count===3&&same(R.partition.accepted,[module]));
 ck("full native partition exact",same(R.partition,{accepted:[module],failed:[],incomplete_unaccepted:[],unattempted:[]})&&same(C.original_partition,R.partition)&&C.full_cohort_acceptance_present===true);
 ck("accepted array literal",same(AA,R.accepted_authority)&&AA.length===1&&same(C.original_accepted_records,R.accepted)&&same(p.accepted_record,R.accepted[0])&&same(p.accepted_record,X.accepted_record));
 ck("identity exact",same(Object.fromEntries(["run_id","job_id","run_attempt","head"].map(k=>[k,C.original[k]])),{run_id:52270398887,job_id:161645683161,run_attempt:1,head:"435c4dada5593f9a348c20cdec667121bde1ce39"}));
 ck("saved actual-input identity and no original log",I.log===null&&same(I.scope,S)&&same(I.identity,R.identity));
 ck("case path and pin",C.case_id==="run-52270398887"&&plan.cases.length===1&&plan.cases[0].path==="cases/run-52270398887/CASE.json"&&same(plan.cases[0].pin,H(files[plan.cases[0].path])));
 ck("case success conclusion",C.original_conclusion==="success"&&C.original_conclusion===R.original_job_conclusion);
 ck("exact outer ZIP",C.original.artifact_id===18038643782&&C.original.zip_bytes===9166778&&C.original.zip_sha256==="af612fe640372c059d769d31fe3a804e68a00c137ace56013ff3dc896e0477f1");
 ck("exact inner bundle",C.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&C.original.tar_bytes===9188053&&C.original.tar_sha256==="14ff27148ea085690857ccce8f82c258ac687f5d4fb02655b103f0ebfaa44fa8");
 const artifactResponse=JSON.parse(files["ARTIFACT_METADATA.json"]),arts=artifactResponse.artifacts.filter(x=>x.id===C.original.artifact_id),art=arts[0];
 ck("whole authorized metadata response",same(artifactResponse,JSON.parse(external.artifact_response))&&artifactResponse.artifacts.length===3);
 ck("selected metadata unique and literal",arts.length===1&&same(A.artifact_metadata,art)&&same(A.artifact_metadata_response_pin,H(files["ARTIFACT_METADATA.json"])));
 ck("artifact identity pins",art.name===C.original.artifact_name&&art.size_in_bytes===C.original.zip_bytes&&art.digest==="sha256:"+C.original.zip_sha256&&art.expired===false&&art.workflow_run.id===C.original.run_id&&art.workflow_run.head_sha===C.original.head);
 ck("current original frozen scope literal",files["cases/"+C.case_id+"/ORIGINAL_SCOPE.json"]===external.scope&&same(C.original_scope,S)&&same(C.original_scope_pin,H(external.scope)));
 ck("scope current1/4/124/3",S.new_module_count===1&&S.new_endpoint_count===4&&S.old_module_count===124&&S.new_native_stages===3&&S.targets.length===1);
 ck("original runtime source identity",C.original_source_packet_commit==="61ca8711436764f3a547111ef92cff96b2f1cb18"&&C.original_source_packet_commit===X.source_packet_commit&&C.original_source_packet_commit===S.source_commit);
 ck("complete historical124 context",C.original_old_module_count===124&&Object.keys(C.expected_old_objects).length===124&&same(C.expected_old_objects,R.complete_expected_old_objects));
 ck("current union complete and not promoted",U.provider_count===124&&U.providers.length===124&&U.source_object_files===248&&U.order.length===124&&!U.order.includes(module));
 ck("historical context exact hash",C.dependency_context_sha256===X.dependency_context_sha256&&C.dependency_context_sha256==="2c87dd89badb94d93e0681687db9198bc707eb6f6614de8dc232b08fd6fe5a4c");
 const by=Object.fromEntries(U.providers.map(r=>[r.module,r]));
 for(const row of U.providers)ck("historical original object "+row.module,same(C.expected_old_objects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256}));
 ck("accepted Task16 and32 retained",by["P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"].object.sha256==="ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34"&&by["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"].object.sha256==="22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb");
 ck("whole union pin",same(H(external.union),X.retained_provider_union_pin)&&same(H(external.union),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,A.existing_provider_union[k]]))));
 ck("whole original controller pin",same(H(external.controller),X.source_controller_pin));
 ck("exact current source and audit bytes",source===external.source&&audit===external.audit&&same(H(source),p.source)&&same(H(audit),p.audit));
 ck("current source/audit authority",same(p.source_authority,X.source_origin)&&same(p.audit_authority,X.audit_origin));
 ck("unchanged mathematical source/audit origins",X.source_origin.commit==="945e5025f6cafffe41df2937b1894415dec7ef9a"&&X.audit_origin.commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2");
 ck("genuine exact authority",H(external.genuine).sha256===X.source_review.sha256&&G.schema==="p196-independent-source-api-review-v1");
 ck("all four APIs and imported examples",api.public_names.length===4&&api.example_count===4&&same(api.public_names,p.endpoints)&&same(p.endpoints,p.accepted_record.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete current API map "+k,same(api[k],p.full_type[k])&&same(api[k],X.full_type_inventory[k]));
 for(const e of api.public_names){ck("source/audit complete exact type "+e,api.raw_public_types[e]===api.raw_expanded_types[e]);ck("all exact caller arguments "+e,api.calls[e].endpoint===e&&same(api.calls[e].args,api.argument_order[e]));}
 ck("current target full API",same(S.targets[0].endpoints,p.endpoints)&&S.targets[0].explicit_imported_types===4&&same(S.targets[0].argument_order,api.argument_order)&&same(S.targets[0].explicit_argument_counts,api.explicit_argument_counts));
 const im=source.split("\n").filter(l=>l.trim().startsWith("import ")).map(l=>l.trim().slice(7));
 ck("exact four direct imports",im.length===4&&same(im,p.imports)&&same(im,X.imports)&&same(im,S.targets[0].imports));
 ck("exact projected direct source/object set",same(Object.keys(p.direct_dependency_pins).sort(),[...im].sort()));
 for(const dep of im)ck("literal direct source/object dependency "+dep,same(p.direct_dependency_pins[dep],{source:{bytes:by[dep].source.bytes,sha256:by[dep].source.sha256},object:{bytes:by[dep].object.bytes,sha256:by[dep].object.sha256}}));
 ck("single fresh original index",p.original_target_index===1&&C.providers.length===1&&S.targets[0].module===module&&p.module===module);
 ck("standalone-only receiving authority",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false);
 const mp=module.replace(/\./g,"/"),expected={source:"actual-target-files/"+mp+".lean",object:"actual-target-files/"+mp+".olean",audit:"original-target-inputs/"+module+"/audit.lean.txt",accepted_record:"accepted-modules/"+module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 ck("exact seven provider members",same(p.member_paths,expected));
 ck("exact three shared metadata members",same(C.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ck("unique ten selected members",new Set([...Object.values(expected),...Object.values(C.shared_member_paths)]).size===10&&C.selected_member_count===10);
 ck("exact accepted object",same(p.object,{bytes:1840280,sha256:"f58a871860e2836cb7a7666963fb1e87c2de64f8d743c1afbc63436b35f94909"})&&same(p.object,X.object));
 const kinds=["compile","replay","audit"],beforeMap={[module]:null},afterMap={[module]:p.object},srcMap={[module]:p.source.sha256};
 const saved=X.original_stage_records.map(({name,...s})=>s);
 ck("all three complete saved stage records",same(p.saved_stage_records,saved)&&saved.length===3);
 let known=p.source.bytes+p.audit.bytes+p.object.bytes+H(jsonBytes(p.accepted_record)).bytes;
 for(let i=0;i<3;i++){const s=saved[i],r=p.accepted_record.stage_receipts[i],b=X.original_stage_record_bindings[i],pin=H(jsonBytes(s));known+=pin.bytes;
  ck("original serialized receipt "+kinds[i],pin.sha256===r.sha256&&r.status==="PASS"&&r.name==="01-"+kinds[i]);
  ck("complete recorded receipt pin "+kinds[i],same(B.serialized_record_pins[i],{name:r.name,...pin,status:"PASS"}));
  ck("saved formal receipt binding "+kinds[i],b.checks_passed===true&&b.status==="PASS"&&b.receipt_sha256===r.sha256);
  ck("successful current stage "+kinds[i],s.module===module&&s.kind===kinds[i]&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
  ck("whole current source maps "+kinds[i],same(s.source_hashes_before,srcMap)&&same(s.source_hashes_after,srcMap));
  ck("same original object maps "+kinds[i],same(s.object_hashes_before,i===0?beforeMap:afterMap)&&same(s.object_hashes_after,afterMap));
  ck("exact direct object map "+kinds[i],same(s.direct_dependency_bindings,Object.fromEntries(im.map(m=>[m,p.direct_dependency_pins[m].object]))));
  ck("original context and resources "+kinds[i],s.dependency_context_sha256===C.dependency_context_sha256&&s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0);
  ck("original bounded wall clocks "+kinds[i],Number.isFinite(s.elapsed_seconds)&&s.elapsed_seconds>=0&&s.elapsed_seconds<=1200&&Number.isFinite(s.aggregate_wall_seconds)&&s.aggregate_wall_seconds>=0&&s.aggregate_wall_seconds<=1200);
  ck("original one-thread environment "+kinds[i],s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.environment.LC_ALL==="C"&&s.environment.LEAN_PATH===C.runtime.context_path);
  const lean=saved[0].command[0],cmd=i===0?[lean,...C.runtime.flags,"-o",mp+".olean",mp+".lean"]:i===1?[p.accepted_record.checker.path,"-v",module]:[lean,...C.runtime.flags,"ImportedAudit1.lean"];
  ck("exact original command "+kinds[i],same(s.command,cmd)&&s.cwd===C.runtime.context_path);
 }
 ck("three formal receipt records exact",same(B.bindings,X.original_stage_record_bindings)&&same(B.accepted_receipts,p.accepted_record.stage_receipts)&&B.serialized_record_pins.length===3);
 ck("all four axiom sets admitted",same(Object.keys(p.accepted_record.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(p.accepted_record.observed_axioms).every(v=>v.length===new Set(v).size&&v.every(a=>["Classical.choice","Quot.sound","propext"].includes(a))));
 ck("exact strict flags",same(C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 ck("runtime checker/Lean unchanged",same(C.runtime,JSON.parse(prior.case).runtime)&&C.runtime.checker_sha256===p.accepted_record.checker.sha256);
 ck("exact measured object cap",C.limits.max_object_bytes===1840280);
 ck("exact measured archive caps",C.limits.max_zip_bytes===9166778&&C.limits.max_tar_gzip_bytes===9188053&&C.limits.max_zip_uncompressed_bytes===9188053);
 ck("exact selected-total cap",known===1875550&&C.limits.max_selected_total_bytes===known+3*1048576&&C.limits.max_selected_total_bytes===5021278&&A.caps.known_selected_nonshared_bytes===known);
 const oldLimits=JSON.parse(prior.case).limits;
 for(const k of ["max_metadata_bytes","max_total_uncompressed_bytes","max_tar_members","max_zip_members"])ck("unchanged generic cap "+k,C.limits[k]===oldLimits[k]);
 ck("archive root-owned unspent",C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&same(C.archive_latch,A.archive_latch)&&same(C.archive_latch,intent.archive_latch));
 ck("original log/parser closed",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&A.original_log_body_read===false);
 ck("metadata-only read disclosed",A.artifact_metadata_reads===1&&A.artifact_metadata_request.requests===1&&A.artifact_metadata_request.run_id===52270398887&&A.artifact_metadata_request.tool==="github_fetch_workflow_run_artifacts");
 ck("no preparation payload/native/ref actions",A.original_payload_requests_by_author===0&&A.original_archive_requests===0&&A.original_parser_invocations===0&&A.source_author_original_log_reads===0&&A.opaque_body_reads===0&&A.native_processes===0&&A.accepted_proof_replays===0&&A.ref_mutations===0);
 ck("retained124 prospective125 only",A.old_module_count===124&&A.prospective_import_provider_count===125&&intent.historical_provider_count===124&&intent.prospective_provider_count===125&&!intent.provider_retention_performed);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-task33-receiver-author-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,
 selected_module_count:1,full_endpoint_count:4,selected_member_count:10,original_stage_receipts:3,historical_provider_count:124,prospective_provider_count:125,
 original_payload_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,
 qualification:"Current source/data checks only. The receiver, Python validator, actual original parser, Lean and proof checker were not executed. One artifact metadata listing is separately disclosed."};
}
if(typeof module!=="undefined")module.exports={checkTask33Receiver};
