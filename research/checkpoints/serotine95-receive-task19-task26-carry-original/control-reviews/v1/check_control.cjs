"use strict";
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}
const blocks=s=>{const m=[...s.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));};
const pythonJSON=(v)=>{const sort=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(sort):Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]))):x;return (JSON.stringify(sort(v),null,2).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"))+"\n");};

function canonical(x){return x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;}
function run(I,H){
 const checks=[],ck=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(!ok?{detail}:{} )});},eq=(id,a,b)=>ck(id,JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),{actual:a,expected:b});
 const X=Object.fromEntries(I.references.map(r=>[r.alias,r])),T=k=>X[k].content,J=k=>JSON.parse(T(k)),pin=k=>H(T(k)),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const prefix="research/checkpoints/serotine95-receive-task19-task26-carry-original",source="04b0d6cd9dc2746272772bcf128c976ad66ed8b6";
 const P=J("current/RECEIVE_PLAN.json"),C=J("current/cases/run-52289908648/CASE.json"),S=J("authority/scope"),U=J("authority/union"),R=J("authority/result"),A=J("authority/input");
 const B=J("binding/binding/ACTUAL_SOURCE_BINDING.json"),K=J("binding/CURRENT_REVIEW_CONTRACT.json"),D=J("current/CONTROL_DELTA.json"),F=J("current/FUNCTION_BINDINGS.json"),E=J("current/TRANSPORT_EXCEPTION.json");
 const Q=J("current/INPUT_AUTHORITY.json"),SB=J("current/STAGE_RECORD_BINDINGS.json"),AR=J("author/report");
 const src=T("current/receive_originals.py"),val=T("current/validate_originals.py"),wf=T("current/workflow_candidate.yml.txt"),bs=blocks(src),bo=blocks(T("baseline/receive_originals.py"));
 const count=(s,x)=>s.split(x).length-1,contains=(id,s,parts)=>parts.forEach((p,i)=>ck(id+"/"+i,s.includes(p),p));
 eq("input-count",I.references.length,44);ck("ordinary-only",I.references.every(r=>r.complete===true&&r.kind==="ordinary-utf8-text"&&!/ORIGINAL_JOB_LOG\.txt$|\.olean$|\.zip$|\.tar\.gz$/.test(r.path)));
 for(const r of I.references)eq("input-pin/"+r.alias,H(r.content),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 eq("author-count-separate",[AR.fresh_source_checks,AR.fresh_input_pin_checks,AR.returned_checks,AR.checks_failed],[571,41,612,0]);
 eq("author-source",AR.source_commit,source);eq("author-binding",AR.binding_commit,"20fb1c55e4851ef5224b3c8b7008ede61eafa033");
 eq("actual-source",I.actual.proofs.source.commit.sha,source);eq("actual-source-tree",B.source_tree,I.actual.proofs.source.commit.tree.sha);eq("actual-source-subtree",B.source_subtree,I.actual.proofs.source.leaf.sha);
 eq("actual-source-parent",I.actual.proofs.source.commit.parents.map(p=>p.sha),["ec81c7c24f5baebc7c3b05ce5781e927be9de00e"]);
 eq("actual-binding-parent",I.actual.proofs.binding.commit.parents.map(p=>p.sha),[source]);
 eq("actual-author-parent",I.actual.proofs.author.commit.parents.map(p=>p.sha),[I.actual.proofs.binding.commit.sha]);
 eq("actual-final-parent",I.actual.proofs.final.commit.parents.map(p=>p.sha),[I.actual.proofs.author.commit.sha]);
 eq("actual-final","6cfc34007aed0eda77bcba7b6971f0bec36fbe95",I.actual.proofs.final.commit.sha);
 for(const [name,n] of [["source_delta",22],["binding_delta",2],["author_delta",10],["receipt_delta",1]]){
   eq("actual-delta-count/"+name,I.actual[name].length,n);
   ck("actual-delta-only-add/"+name,I.actual[name].every(d=>d.status==="ADD"&&d.before===null&&d.path.startsWith(prefix+"/")&&d.after.mode==="100644"&&d.after.type==="blob"));
 }
 eq("source-core-count",Object.keys(B.core_files).length,22);
 for(const d of I.actual.source_delta){const rel=d.path.slice(prefix.length+1);eq("actual-core-leaf/"+rel,{bytes:d.after.size,git_blob:d.after.sha},{bytes:pin("current/"+rel).bytes,git_blob:pin("current/"+rel).git_blob});eq("bound-core-pin/"+rel,B.core_files[rel],{commit:source,path:prefix+"/"+rel,...pin("current/"+rel)});}
 eq("core-manifest-sum",B.source_core_bytes,Object.keys(B.core_files).reduce((s,k)=>s+pin("current/"+k).bytes,0));
 eq("current-contract-origin",K.reviewed_source_commit,source);eq("current-contract-schema",K.report_schema,"p196-one-bundle-task19-task26-receiver-control-review-v1");eq("current-binding-source",B.source_commit,source);
 eq("current-binding-prefix",B.prefix,prefix);eq("current-control-author",B.current_control_excludes,"Native117 /root/native117_retry");
 for(const [key,path] of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"],["stage_pin","NativeGate.stage.py.txt"],["transport_exception_pin","TRANSPORT_EXCEPTION.json"]])eq("current-contract-pin/"+key,K[key],pin("current/"+path));
 for(const [key,expected] of [["prior_archive_tool_requests",1],["authorized_receiver_archive_requests",1],["combined_archive_transfer_limit",2]]){eq("binding-account/"+key,B[key],expected);eq("contract-account/"+key,K[key],expected);}
 eq("prepared-source-pending",P.reviewed_source_commit,null);eq("prepared-activation-pending",P.activation_base,null);eq("prepared-controls-pending",[P.root_review,P.independent_review,P.prepared_plan_sha256],[null,null,null]);
 eq("binding-custody-pending",[B.receiver_executed,B.new_carrier_origins,B.current_controls],[false,null,null]);
 function frames(label,before,after,fs){let x=before;for(const f of fs){eq(label+"/forward-count/"+f.id,count(x,f.before),f.count);x=x.split(f.before).join(f.after);}eq(label+"/whole-forward",x,after);for(const f of [...fs].reverse()){eq(label+"/inverse-count/"+f.id,count(x,f.after),f.count);x=x.split(f.after).join(f.before);}eq(label+"/whole-inverse",x,before);}
 eq("receiver-frame-count",D.receiver_frames.length,21);eq("workflow-frame-count",D.workflow_frames.length,4);
 frames("receiver",T("baseline/receive_originals.py"),src,D.receiver_frames);frames("workflow",T("baseline/workflow_candidate.yml.txt"),wf,D.workflow_frames);
 eq("all-callables",Object.keys(bs),Object.keys(bo));eq("callable-count",Object.keys(bs).length,26);
 const changed=[];for(const f of F.functions){eq("callable-before/"+f.name,H(bo[f.name]),f.before);eq("callable-after/"+f.name,H(bs[f.name]),f.after);eq("callable-literal/"+f.name,bo[f.name]===bs[f.name],f.literal);if(bo[f.name]!==bs[f.name])changed.push(f.name);}
 eq("changed-callables",changed,["review_gate","publish_group","publish_batch","main"]);eq("literal-count",F.literal_count,22);
 eq("validator-whole-literal",val,T("baseline/validate_originals.py"));eq("strict-stage-literal",T("current/NativeGate.stage.py.txt"),T("baseline/NativeGate.stage.py.txt"));
 eq("strict-stage-size",pin("current/NativeGate.stage.py.txt").bytes,5290);eq("strict-stage-original-occurrence",count(T("authority/controller"),T("current/NativeGate.stage.py.txt")),1);
 eq("actual-program-prefix",/^PREFIX = "([^"]+)"$/m.exec(src)[1],prefix);
 eq("workflow-prefix-occurrences",count(wf,prefix),4);
 ck("no-superseded-prefix",!src.includes("research/checkpoints/serotine95-receive-task19-task26-original")&&!wf.includes("research/checkpoints/serotine95-receive-task19-task26-original"));
 eq("workflow-pin",P.workflow_pin,pin("current/workflow_candidate.yml.txt"));
 contains("workflow-current-command",wf,[prefix+"/receive_originals.py receive",prefix+"/validate_originals.py","persist-credentials: false","cancel-in-progress: false","contents: write","actions: read","if: always()"]);
 contains("review-gate-current-authority",bs.review_gate,[
  '"p196-one-bundle-task19-task26-receiver-control-review-v1"',
  'report["source_commit"] == source and report["checks_failed"] == 0 and report["checks_passed"] > 0',
  'report["receiver_sha256"] == sha(receiver_raw) and report["validator_sha256"] == sha(validator_raw)',
  'report["workflow_sha256"] == sha(workflow_raw) and report["prepared_plan_sha256"] == sha(prepared)',
  'report["reviewer"] != "Native117 /root/native117_retry"',
  'len(reviewers) == 2',
  'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")',
  'git_show(source, PREFIX + "/" + name) == raw',
  'config["group_count"] == len(cases) == 1 and config["selected_module_count"] == 2',
  'config["selected_member_count"] == 17 and config["full_endpoint_count"] == 6',
  'report["transport_exception_sha256"] == config["input_pins"]["TRANSPORT_EXCEPTION.json"]["sha256"]',
  'case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'
 ]);
 eq("plan-pins-count",Object.keys(P.input_pins).length,14);for(const [path,p] of Object.entries(P.input_pins))eq("plan-current-input/"+path,p,pin("current/"+path));
 eq("case-plan-pin",P.cases,[{case_id:C.case_id,path:"cases/run-52289908648/CASE.json",pin:pin("current/cases/run-52289908648/CASE.json")}]);
 eq("scope-whole-bytes",T("current/cases/run-52289908648/ORIGINAL_SCOPE.json"),T("authority/scope"));eq("case-scope",C.original_scope,S);eq("input-frozen-scope",A.scope,S);
 eq("scope-pin",C.original_scope_pin,pin("authority/scope"));eq("scope-counts",[S.new_module_count,S.new_endpoint_count,S.new_native_stages,S.old_module_count],[3,14,9,124]);
 eq("case-selected-counts",[C.providers.length,C.selected_member_count,C.original_old_module_count],[2,17,124]);
 eq("plan-selected-counts",[P.group_count,P.selected_module_count,P.full_endpoint_count,P.selected_member_count],[1,2,6,17]);
 eq("original-identity",R.identity,{run_id:52289908648,job_id:161710630535,run_attempt:1,head:"a21c69eb3ff94f73a0d2d0f5f33b56c194b34487"});
 for(const key of Object.keys(R.identity))eq("case-original/"+key,C.original[key],R.identity[key]);
 eq("original-job-conclusion",C.original_conclusion,"failure");eq("formal-status",R.status,"TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");ck("formal-valid",R.transcript_valid===true&&R.partial_acceptance_verified===true&&R.checks_failed===0);
 eq("formal-current-counts",[R.accepted_module_count,R.accepted_endpoint_count,R.native_stage_count],[2,6,7]);
 eq("case-original-packet",C.original_source_packet_commit,"d228a14fbc07cd71a9f4c1fc372935c48759ceb6");
 eq("formal-selected-modules",R.verified_accepted_modules,C.providers.map(p=>p.module));eq("plan-order",P.module_order,R.verified_accepted_modules);
 eq("partial-partition",C.original_partition,R.partition);eq("failed-third",R.partition.failed,["P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"]);
 eq("complete-cohort-false",C.full_cohort_acceptance_present,false);eq("case-accepted-records",C.original_accepted_records,R.accepted);
 eq("no-original-log-input",A.log,null);eq("saved-source-controller-pin",Q.source_packet.bytes,pin("authority/controller").bytes);
 eq("inner-bundle-authority",{member:C.original.tar_member,bytes:C.original.tar_bytes,sha256:C.original.tar_sha256,mode:"standalone"},R.original_inner_bundle);
 eq("artifact-selected",[C.original.artifact_id,C.original.zip_bytes,C.original.zip_sha256],[18048615761,9912806,"6428d34fd388f043759baf9feb1d7a01c60168a8bc6b250a674fac0e2c1e4bbc"]);
 eq("artifact-expectation",J("current/ARTIFACT_EXPECTATION.json").original,C.original);
 eq("transport-original",E.original,C.original);
 eq("transport-scope",E.authorized_receiver_transfer,{owner:"Root95",maximum_requests:1,initial_requests:0,initial_state:"UNREQUESTED0",scope:"THIS_AUTHORIZED_RECEIVER_TRANSFER_ONLY",transport:"STANDARD_GITHUB_TOKEN_ACTIONS_READ",endpoint:"actions/artifacts/18048615761/zip",automatic_retry:false});
 eq("prior-tool-history",E.prior_archive_tool_acquisition,{owner:"Root95",requests:1,state:"CLOSED_SPENT1",artifact_id:18048615761,saved_file_id:"file_0000000090009230bcb1a68cff3c14d5",saved_filename:"P196_Task19_Task26_Original_52289908648.zip"});
 eq("case-prior-history",C.prior_archive_tool_acquisition,E.prior_archive_tool_acquisition);eq("authority-prior-history",Q.prior_archive_tool_acquisition,E.prior_archive_tool_acquisition);
 eq("transport-latches",[E.original_terminal_latch,E.saved_parser_latch,C.original_terminal_latch,C.saved_parser_latch],Array(4).fill("CLOSED_SPENT1"));
 eq("case-local-latch",Object.fromEntries(["owner","state","requests","maximum_requests","scope"].map(k=>[k,C.archive_latch[k]])),{owner:"Root95",state:"UNREQUESTED0",requests:0,maximum_requests:1,scope:"THIS_AUTHORIZED_RECEIVER_TRANSFER_ONLY"});ck("case-local-latch-evidence",typeof C.archive_latch.evidence==="string"&&C.archive_latch.evidence.includes("combined2"));
 eq("case-exception-hash",C.transport_exception_sha256,pin("current/TRANSPORT_EXCEPTION.json").sha256);
 eq("combined-limits",[P.combined_archive_transfer_limit,C.combined_archive_transfer_limit,E.combined_archive_transfer_limit],[2,2,2]);
 eq("one-new-request",[P.original_download_limit,P.per_original_download_limit,P.automatic_retry],[1,1,false]);
 const persisted=bs.receive.indexOf('record_state()'),request=bs.receive.indexOf('"/zip"');
 ck("latch-persisted-before-transfer",bs.receive.indexOf('"UNKNOWN_NO_RETRY"')>=0&&persisted>bs.receive.indexOf('"UNKNOWN_NO_RETRY"')&&request>persisted);
 contains("immutable-publication",bs.publish_files,['"git/commits", "POST"','actual["tree"]["sha"] == tree["sha"]','leaf["sha"] == pins(raw)["git_blob"]']);
 eq("local-receipts-multipliers",count(src,'"original_stage_receipts": 3 * len(verified)'),2);
 contains("batch-fixed-counts",bs.publish_batch,['"selected_module_count": 2, "selected_member_count": 17','"original_stage_receipts": 6','"combined_archive_transfers": 2','"prior_archive_tool_requests": 1','"receiver_archive_requests": 1']);
 contains("descriptor-fixed-scope",bs.publish_group,['"combined_archive_transfers": 2','"prior_archive_tool_requests": 1','"original_partition": case["original_partition"]','"canonical_keys": {module: None for module in verified}','"expected_old_objects": case["expected_old_objects"]','"full_public_types": {row["module"]: row["full_type"] for row in case["providers"]}']);
 contains("main-no-retry",bs.main,['not OUT.exists() and not OUT.is_symlink()','"prior_archive_tool_requests": 1','"combined_archive_transfer_limit": 2','"FAILED_NO_AUTOMATIC_RETRY"']);
 eq("no-reference-mutation",P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]);
 ck("no-original-or-native-command",!/\b(?:fetch_workflow_job_logs|download_workflow_artifact)\b/.test(src)&&!/\["(?:lean|lake|lean4checker)"|\["git", "(?:push|update-ref)"/.test(src));
 eq("historical-union-counts",[U.provider_count,U.ready_provider_count,U.source_object_files,U.providers.length],[124,124,248,124]);
 eq("historical-order",U.order,U.providers.map(p=>p.module));eq("historical-case-membership",Object.keys(C.expected_old_objects).sort(),U.order.slice().sort());
 eq("formal-complete-old-objects",C.expected_old_objects,R.complete_expected_old_objects);
 const available={};for(const p of U.providers){eq("retained-object/"+p.module,C.expected_old_objects[p.module],pair(p.object));available[p.module]={source:pair(p.source),object:pair(p.object)};}
 ck("separate-task33-not-added",!U.order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 const allPaths=Object.values(C.shared_member_paths),serialized=[],sourceHashes=Object.fromEntries(S.targets.map(t=>[t.module,t.source_sha256]));let nonshared=0,epcount=0;
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
 for(let i=0;i<C.providers.length;i++){
  const p=C.providers[i],short=p.module.split(".").pop(),id="provider/"+short,record=R.accepted[i],auth=R.accepted_authority[i],target=S.targets[i];
  eq(id+"/original-index",p.original_target_index,i+1);eq(id+"/target-module",target.module,p.module);eq(id+"/accepted-record",p.accepted_record,record);eq(id+"/authority-record",auth.accepted_record,record);
  eq(id+"/authority-source",p.source_authority,auth.source_origin);eq(id+"/authority-audit",p.audit_authority,auth.audit_origin);eq(id+"/authority-full-types",p.full_type,auth.full_type_inventory);
  eq(id+"/authority-types",p.full_type,R.full_type_inventory.modules[i]);
  eq(id+"/object",p.object,record.object);eq(id+"/context",C.dependency_context_sha256,record.dependency_context_sha256);
  eq(id+"/source-pin",p.source,pin("authority/source"+i));eq(id+"/audit-pin",p.audit,pin("authority/audit"+i));
  eq(id+"/source-copy",T("current/cases/run-52289908648/sources/"+short+".lean.txt"),T("authority/source"+i));eq(id+"/audit-copy",T("current/cases/run-52289908648/audits/"+short+".lean.txt"),T("authority/audit"+i));
  eq(id+"/source-origin",{commit:X["authority/source"+i].commit,path:X["authority/source"+i].path,...pin("authority/source"+i)},p.source_authority);
  eq(id+"/audit-origin",{commit:X["authority/audit"+i].commit,path:X["authority/audit"+i].path,...pin("authority/audit"+i)},p.audit_authority);
  const api=extract(T("authority/source"+i),T("authority/audit"+i),p.module);
  for(const m of maps)eq(id+"/complete-"+m,api[m],p.full_type[m]);eq(id+"/all-endpoints",api.endpoints,p.endpoints);
  for(const ep of api.endpoints){eq(id+"/imported-caller/"+ep,api.calls[ep],{name:ep,args:api.argument_order[ep]});ck(id+"/allowed-axioms/"+ep,new Set(record.observed_axioms[ep]).size===record.observed_axioms[ep].length&&record.observed_axioms[ep].every(x=>["Classical.choice","propext","Quot.sound"].includes(x)));}
  eq(id+"/explicit-type-count",record.explicit_imported_types,api.endpoints.length);epcount+=api.endpoints.length;
  const imports=[...T("authority/source"+i).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);eq(id+"/imports",p.imports,imports);eq(id+"/direct-set",Object.keys(p.direct_dependency_pins).sort(),imports.slice().sort());
  for(const dep of imports)eq(id+"/direct/"+dep,p.direct_dependency_pins[dep],available[dep]);
  eq(id+"/no-new-key",[p.accepted_key,record.canonical_replay_key,record.trace],[null,null,null]);eq(id+"/no-authority-invention",[record.canonical_verifier_invoked,record.ledger_written,record.old_module_builds,record.old_module_replays,record.old_mathematical_credit],[false,false,0,0,0]);
  const modulePath=p.module.replace(/\./g,"/"),paths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const kind of ["compile","replay","audit"])paths[kind+"_receipt"]="stages/"+String(i+1).padStart(2,"0")+"-"+kind+".json";
  eq(id+"/exact-seven-paths",p.member_paths,paths);allPaths.push(...Object.values(paths));
  const before=Object.fromEntries(S.targets.map((t,j)=>[t.module,j<i?C.providers[j].object:null])),after={...before,[p.module]:p.object};
  eq(id+"/three-saved-stages",p.saved_stage_records.length,3);
  for(let ki=0;ki<3;ki++){
   const kind=["compile","replay","audit"][ki],stage=R.stages[3*i+ki],{name,...body}=stage,sid=id+"/"+kind,ph=H(pythonJSON(body));
   eq(sid+"/saved-full-stage",p.saved_stage_records[ki],body);eq(sid+"/receipt-pin",record.stage_receipts[ki],{name,sha256:ph.sha256,status:"PASS"});
   eq(sid+"/serialized-whole-pin",SB.serialized_record_pins[3*i+ki],{name,status:"PASS",...ph});serialized.push({name,content:pythonJSON(body),...ph});
   eq(sid+"/all-source-before",body.source_hashes_before,sourceHashes);eq(sid+"/all-source-after",body.source_hashes_after,sourceHashes);
   eq(sid+"/objects-before",body.object_hashes_before,kind==="compile"?before:after);eq(sid+"/objects-after",body.object_hashes_after,after);
   eq(sid+"/direct-object-bindings",body.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available[d].object])));
   eq(sid+"/failure-flags",[body.status,body.returncode,body.failure,body.warning_seen,body.interrupted,body.timed_out],["PASS",0,null,false,false,false]);
   eq(sid+"/context",body.dependency_context_sha256,C.dependency_context_sha256);
   const lean=body.environment.LEAN_SYSROOT+"/bin/lean",checker=record.checker.path;
   const command=kind==="compile"?[lean,...C.runtime.flags,"-o",modulePath+".olean",modulePath+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...C.runtime.flags,"ImportedAudit"+(i+1)+".lean"];
   eq(sid+"/command",body.command,command);eq(sid+"/cwd",body.cwd,C.runtime.context_path);eq(sid+"/leanpath",body.environment.LEAN_PATH,C.runtime.context_path);
   eq(sid+"/threads",[body.environment.LEAN_NUM_THREADS,body.environment.KERNEL_REPLAY_JOBS,body.environment.KERNEL_REPLAY_BATCH_SIZE],["1","1","1"]);
   eq(sid+"/locale",body.environment.LC_ALL,"C");eq(sid+"/address-space",body.address_space_limit_bytes,8589934592);
   ck(sid+"/single-cpu",body.cpu_affinity.length===1&&Number.isInteger(body.cpu_affinity[0])&&body.cpu_affinity[0]>=0);
   ck(sid+"/finite-time",["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(body[k])&&body[k]>=0&&body[k]<=1200));
   eq(sid+"/checker",record.checker.sha256,C.runtime.checker_sha256);nonshared+=ph.bytes;
  }
  nonshared+=p.source.bytes+p.object.bytes+p.audit.bytes+H(pythonJSON(record)).bytes;
  available[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 eq("complete-six-endpoints",epcount,6);eq("all-selected-unique-paths",[allPaths.length,new Set(allPaths).size],[17,17]);
 ck("safe-selected-paths",allPaths.every(p=>p&&!p.startsWith("/")&&!p.split("/").some(x=>x===".."||x===".")&&!/[\\\0]/.test(p)));
 eq("known-nonshared-bytes",nonshared,3826087);eq("aggregate-cap",C.limits.max_selected_total_bytes,nonshared+3*1048576);
 eq("all-limits",C.limits,{max_metadata_bytes:1048576,max_object_bytes:1931536,max_selected_total_bytes:6971815,max_tar_gzip_bytes:9940084,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:9912806,max_zip_members:32,max_zip_uncompressed_bytes:9940084});
 eq("same-task19-object-imported",C.providers[1].direct_dependency_pins[C.providers[0].module],{source:pair(C.providers[0].source),object:pair(C.providers[0].object)});
 eq("receipt-list",SB.accepted_receipts,C.providers.flatMap(p=>p.accepted_record.stage_receipts));eq("receipt-binding-scope",SB.bindings,R.stage_record_bindings.slice(0,6));
 eq("strict-flags",C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]);
 const correction=J("current/CURRENT_SOURCE_CORRECTION.json");ck("prior-defect-disclosed",JSON.stringify(correction).includes("d1cd0d50490a6046533b448bb3a40cbc98ce2b54")&&JSON.stringify(correction).includes("558"));
 return {schema:"p196-task19-task26-v1-current-control-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,serialized_receipts:serialized,qualification:"Pure source/data verification only. No receiver, original parser, archive, opaque object, Lean, or old author suite is executed."};
}
module.exports={run,extract,canonical,pythonJSON};
