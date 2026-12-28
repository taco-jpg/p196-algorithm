function checkWidthElevenReceiver(I,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),obj=x=>JSON.parse(x),pin=x=>H(x),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const F=I.current,O=I.baseline,A=obj(I.acceptance),R=obj(I.result),S=obj(I.frozen_scope),U=obj(I.provider_union117),L=obj(I.closure),P=obj(F["RECEIVE_PLAN.json"]),C=obj(F["cases/run-52189351223/CASE.json"]),V=C.providers[0],D=obj(F["CONTROL_DELTA.json"]),B=obj(F["FUNCTION_BINDINGS.json"]),authority=obj(F["INPUT_AUTHORITY.json"]),contract=obj(F["REVIEW_CONTRACT.json"]),ready=obj(F["READINESS.json"]),protocol=obj(F["DESCRIPTOR_PROTOCOL.json"]);
 ck("twenty complete core files",Object.keys(F).length===20);
 for(const name of Object.keys(F))ck("core role text "+name,typeof F[name]==="string"&&F[name].length>0);
 const manifest=obj(F["CURRENT_FILE_MANIFEST.json"]);
 ck("manifest nineteen nonself roles",manifest.files.length===19&&manifest.manifest_self_excluded===true);
 for(const r of manifest.files)ck("whole manifest identity "+r.path,eq(pin(F[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 for(const [role,file] of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  let text=O[file];const d=D[role];ck(role+" complete before pin",eq(pin(text),d.before));
  for(const frame of d.frames){ck(role+" forward frame "+frame.id,text.split(frame.before).length-1===frame.count);text=text.split(frame.before).join(frame.after);}
  ck(role+" complete forward result",text===F[file]&&eq(pin(text),d.after));
  for(const frame of [...d.frames].reverse()){ck(role+" inverse frame "+frame.id,text.split(frame.after).length-1===frame.count);text=text.split(frame.after).join(frame.before);}
  ck(role+" complete inverse result",text===O[file]);
 }
 ck("eighteen receiver and five workflow frames",D.receiver.frames.length===18&&D.workflow.frames.length===5);
 ck("whole validator remains literal",F["validate_originals.py"]===O["validate_originals.py"]&&pin(F["validate_originals.py"]).bytes===14690&&pin(F["validate_originals.py"]).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 function blocks(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(m.map((x,j)=>[x[1],s.slice(x.index,m[j+1]?.index??s.length)]));}
 const before=blocks(O["receive_originals.py"]),after=blocks(F["receive_originals.py"]),validation=blocks(F["validate_originals.py"]);
 ck("exact receiver block roster",eq(Object.keys(before),Object.keys(after))&&Object.keys(after).length===26);
 const changed=Object.keys(before).filter(k=>before[k]!==after[k]);
 ck("four declared changed source blocks",eq(changed,["review_gate","publish_group","publish_batch","main"])&&eq(B.changed_receiver_blocks,changed));
 for(const name of Object.keys(after)){const row=B.receiver_blocks.find(x=>x.name===name);ck("whole block identity "+name,row&&eq(row.before,pin(before[name]))&&eq(row.after,pin(after[name]))&&row.literal===(before[name]===after[name]));}
 ck("twenty-two inherited receiver blocks",B.unchanged_receiver_blocks.length===22&&B.unchanged_receiver_blocks.every(k=>before[k]===after[k]));
 ck("nine literal validator blocks",Object.keys(validation).length===9&&B.validator_blocks.length===9&&B.validator_blocks.every(r=>r.literal===true&&eq(r.pin,pin(validation[r.name]))));
 ck("native stage reference literal only",I.producer.includes(F["NativeGate.stage.py.txt"])&&pin(F["NativeGate.stage.py.txt"]).bytes===5290&&pin(F["NativeGate.stage.py.txt"]).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d"&&B.native_stage.executed===false);
 ck("new receiver-only original identity",F["receive_originals.py"].includes("ORIGINAL_IDS = ((52189351223, 18006254316),)")&&!/52170111601|17999184046|R95_RECEIVE3_NATIVE8/.test(F["receive_originals.py"]));
 ck("current source author excluded from controls",F["receive_originals.py"].includes('report["reviewer"] != "native117_retry /root/native117_retry"')&&contract.author==="native117_retry /root/native117_retry");
 ck("unarmed prepared plan",P.status==="PREPARED_DATA_ONLY_UNARMED"&&P.activation_base===null&&P.reviewed_source_commit===null&&P.root_review.status===P.independent_review.status&&P.root_review.status==="PENDING"&&P.prepared_plan_sha256===null);
 ck("one exact case one module two endpoints ten members",P.group_count===1&&P.selected_module_count===1&&P.full_endpoint_count===2&&P.selected_member_count===10&&P.cases.length===1&&C.providers.length===1&&C.selected_member_count===10);
 ck("frozen workflow complete pin",eq(pin(F["workflow_candidate.yml.txt"]),P.workflow_pin));
 ck("one-shot and data-only plan",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 ck("all seven ordinary runtime input pins",Object.keys(P.input_pins).length===7);
 for(const [name,p] of Object.entries(P.input_pins))ck("runtime input pin "+name,eq(pin(F[name]),p));
 ck("case row complete pin",P.cases[0].case_id===C.case_id&&P.cases[0].path==="cases/run-52189351223/CASE.json"&&eq(P.cases[0].pin,pin(F[P.cases[0].path])));
 ck("two current control contract",contract.two_distinct_non_author_reviewers_required===true&&contract.report_schema==="p196-one-bundle-width-eleven-receiver-control-review-v1"&&contract.reviewed_source_commit===null);
 ck("all current control program pins",eq(contract.receiver_pin,pin(F["receive_originals.py"]))&&eq(contract.validator_pin,pin(F["validate_originals.py"]))&&eq(contract.workflow_pin,pin(F["workflow_candidate.yml.txt"]))&&eq(contract.prepared_plan_pin,pin(F["RECEIVE_PLAN.json"])));
 ck("complete inherited forbidden workflow list",eq(P.forbidden_active_workflows,[...obj(O["RECEIVE_PLAN.json"]).forbidden_active_workflows,".github/workflows/research-serotine95-receive-three-originals-native8.yml"]));
 ck("old receiver workflow forbidden",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-three-originals-native8.yml")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&eq(contract.forbidden_active_workflows,P.forbidden_active_workflows));
 ck("candidate cannot activate itself",P.workflow_path===".github/workflows/research-serotine95-receive-width-eleven.yml"&&Object.keys(F).every(x=>!x.startsWith(".github/"))&&ready.workflow_active===false);
 ck("closed terminal/parser with unrequested Root payload",C.original_terminal_latch===C.saved_parser_latch&&C.original_terminal_latch==="CLOSED_SPENT1"&&C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1);
 ck("formal acceptance current authority",A.schema==="p196-native-accepted-width-eleven-binding-v1"&&A.status==="NATIVE_ACCEPTED_RETENTION_PENDING"&&A.formal_parser.passed===210&&A.formal_parser.failed===0&&A.formal_parser.invocations===1);
 ck("formal parser accepted-one partition",R.checks_passed===210&&R.checks_failed===0&&R.accepted_module_count===1&&R.accepted_endpoint_count===2&&R.transcript_valid===true&&R.full_cohort_native_acceptance===false&&eq(C.original_partition,R.partition));
 ck("literal accepted module record",eq(C.original_accepted_records,[A.accepted])&&eq(V.accepted_record,A.accepted));
 ck("actual source packet and compiled head",C.original_source_packet_commit===A.source_core&&A.source_core==="f443a3094737188294c7449b53adf6074c728985"&&A.accepted.source_commit===A.identity.head&&A.identity.head==="d8b8e592a2d18cd0697b5219a9942d2cf2e707f1");
 ck("exact original run job attempt",C.original.run_id===52189351223&&C.original.job_id===161385140727&&C.original.run_attempt===1&&C.original.head===A.identity.head);
 ck("partial failure retained",C.original_conclusion===R.original_job_conclusion&&C.original_conclusion==="failure"&&C.full_cohort_acceptance_present===false&&C.original_partition.failed.length===1&&C.original_partition.unattempted.length===5);
 ck("outer ZIP identity",C.original.artifact_id===18006254316&&C.original.artifact_name===A.retention_artifact.name&&C.original.zip_bytes===8331043&&C.original.zip_sha256===A.retention_artifact.digest.slice(7));
 ck("inner tar Root-provided identity",C.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&C.original.tar_bytes===8344740&&C.original.tar_sha256==="d4b64a658a0777f9807e665a5bca0a27a19eacaf462bd7ad6361ba809d76df34"&&C.original.tar_bytes===I.transport.bytes&&C.original.tar_sha256===I.transport.sha256);
 ck("transport provenance no author original access",authority.bundle_transport_authority.reported_by==="Root95 from already-held original text"&&authority.bundle_transport_authority.source_author_original_log_reads===0&&I.transport.new_original_requests===0&&I.transport.new_formal_parser_invocations===0);
 ck("actual whole frozen scope preserved",F["cases/run-52189351223/ORIGINAL_SCOPE.json"]===I.frozen_scope&&eq(C.original_scope,S)&&eq(C.original_scope_pin,pin(I.frozen_scope))&&S.status==="FROZEN"&&S.source_commit===A.source_core&&S.old_module_count===117&&S.new_module_count===7);
 ck("literal original target selection",eq(S.targets[0],A.target)&&V.original_target_index===1&&P.module_order.length===1&&P.module_order[0]===A.accepted.module&&V.module===A.accepted.module);
 ck("historical117 provider contract",U.provider_count===117&&U.providers.length===117&&U.order.length===117&&new Set(U.order).size===117&&C.original_old_module_count===117&&Object.keys(C.expected_old_objects).length===117);
 ck("W11 is the additional accepted provider",!U.order.includes(V.module)&&ready.provider_count_before===117&&ready.provider_count_after_verified_receiving===118&&authority.prospective_import_provider_count===118);
 for(const row of U.providers)ck("historical object "+row.module,eq(C.expected_old_objects[row.module],pair(row.object)));
 for(const [field,text] of [["formal_acceptance",I.acceptance],["original_result",I.result],["original_scope",I.frozen_scope],["existing_provider_union",I.provider_union117],["runtime_closure",I.closure]]){const p=authority[field];ck("whole ordinary authority pin "+field,eq(pin(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 const genuine=obj(I.source_review);
 ck("current source genuine provenance",genuine.reviewed_commit===V.source_authority.commit&&genuine.source_origin_commit===V.source_authority.commit&&genuine.audit_origin_commit===V.audit_authority.commit&&genuine.explicit_imported_types===2&&genuine.checks_failed===0);
 ck("complete genuine input identity",eq(pin(I.source_review),{bytes:A.target.original_source_review.bytes,sha256:A.target.original_source_review.sha256,git_blob:A.target.original_source_review.git_blob}));
 ck("exact selected source and audit",F["cases/run-52189351223/sources/Actual196WidthElevenProfile.lean.txt"]===I.source&&F["cases/run-52189351223/audits/Actual196WidthElevenProfile.lean.txt"]===I.audit&&eq(V.source,pin(I.source))&&eq(V.audit,pin(I.audit)));
 ck("original source authority",V.source_authority.commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&V.source_authority.path===A.target.source_origin_path&&V.source.sha256===A.accepted.source_sha256&&V.source.bytes===6453&&V.source.git_blob==="c946564cf09db25ec3ed2daf01862c395096b78b");
 ck("original audit authority",V.audit_authority.commit==="0deb5686023c895e8702182f240da76c662602a9"&&V.audit_authority.path===A.target.audit_origin_path&&V.audit.bytes===967&&V.audit.git_blob==="5ad29048cf16dc048520f891dc99a82ebf261728");
 ck("accepted object exact pair",eq(V.object,A.accepted.object)&&V.object.bytes===312672&&V.object.sha256==="771fa29c16dbff06974a5db14838dd2ff5a6df5ada0561be7057db7cb8006aea");
 ck("no canonical authority promotion",V.accepted_key===null&&V.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&A.accepted.trace===null&&A.accepted.canonical_replay_key===null&&A.accepted.canonical_verifier_invoked===false&&A.accepted.ledger_written===false);
 ck("exact direct import set",eq(V.imports,A.target.imports)&&eq(V.imports,["P196.Foundations.LychrelDigitSums"])&&eq(Object.keys(V.direct_dependency_pins),V.imports));
 for(const m of V.imports){const row=U.providers.find(x=>x.module===m);ck("exact source-object direct dependency "+m,eq(V.direct_dependency_pins[m],{source:pair(row.source),object:pair(row.object)}));}
 ck("exact full type wrapper",V.full_type.module===V.module&&eq(V.endpoints,A.accepted.endpoints)&&eq(V.full_type.endpoints,V.endpoints)&&V.endpoints.length===2&&A.accepted.explicit_imported_types===2);
 for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete "+map,eq(V.full_type[map],A[map])&&eq(V.full_type[map],obj(I.source_review)[map]));
 ck("complete caller contract",eq(V.full_type.argument_order,A.target.argument_order)&&eq(V.full_type.explicit_argument_counts,A.target.explicit_argument_counts)&&eq(V.endpoints.map(x=>V.full_type.explicit_argument_counts[x]),[3,5]));
 const decl=[...I.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...I.audit.matchAll(/^example\b/gm)];
 ck("two actual source and audit declarations",decl.length===2&&examples.length===2);
 for(let j=0;j<2;j++){const ep=V.endpoints[j],d=decl[j],e=examples[j],p=I.source.slice(d.index+d[0].length,I.source.indexOf(":=",d.index+d[0].length)),a=I.audit.slice(e.index+e[0].length,I.audit.indexOf(":=",e.index+e[0].length));
  ck("whole actual public and audit type "+j,ep.endsWith("."+d[1])&&p===A.raw_public_types[ep]&&a===A.raw_expanded_types[ep]&&p.trim()===A.full_public_types[ep]&&a.trim()===A.full_expanded_types[ep]);
  const application=ep+" "+V.full_type.argument_order[ep].join(" "),tail=I.audit.slice(I.audit.indexOf(":=",e.index+e[0].length)+2,examples[j+1]?.index??I.audit.length).replace(/\s+/g," ");
  ck("complete caller application "+j,tail.includes(application));
 }
 ck("one exact shared-role map",eq(C.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 const slash=V.module.replaceAll(".","/"),paths={source:"actual-target-files/"+slash+".lean",object:"actual-target-files/"+slash+".olean",audit:"original-target-inputs/"+V.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+V.module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 ck("seven exact selected provider paths",eq(V.member_paths,paths));
 const selected=[...Object.values(C.shared_member_paths),...Object.values(V.member_paths)];
 ck("ten unique selected members",selected.length===10&&new Set(selected).size===10&&selected.every(s=>!s.includes("..")&&!s.startsWith("/")&&!s.includes("\\")));
 ck("preserved archive envelope caps",C.limits.max_zip_members===32&&C.limits.max_tar_members===4096&&C.limits.max_total_uncompressed_bytes===134217728&&C.limits.max_metadata_bytes===1048576);
 ck("exact measured transport and object caps",C.limits.max_zip_bytes===C.original.zip_bytes&&C.limits.max_zip_uncompressed_bytes===C.original.tar_bytes&&C.limits.max_tar_gzip_bytes===C.original.tar_bytes&&C.limits.max_object_bytes===V.object.bytes);
 ck("exact aggregate selected cap",C.limits.max_selected_total_bytes===V.source.bytes+V.audit.bytes+V.object.bytes+7*1048576);
 ck("native receipt resource contract",eq(C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&C.runtime.address_space_limit_bytes===8589934592&&C.runtime.max_native_wall_seconds===1200);
 ck("official runtime identity",C.runtime.checker_sha256===L.toolchain.checker.sha256&&C.runtime.lean_sha256===L.toolchain.lean.sha256&&C.runtime.context_path===R.stages[0].cwd);
 ck("exact original context hash",C.dependency_context_sha256===A.accepted.dependency_context_sha256&&C.dependency_context_sha256==="a97cfcacbbd10d6a2f2735caed7e1c8b5865acaa245330bc091ed993780e6214");
 const stages=R.stages.filter(x=>x.module===V.module),stageBindings=obj(F["STAGE_RECORD_BINDINGS.json"]);
 ck("three accepted stages and exact names",stages.length===3&&eq(stages.map(x=>x.name),["01-compile","01-replay","01-audit"])&&eq(stages.map(x=>x.kind),["compile","replay","audit"]));
 const sourceMap=Object.fromEntries(S.targets.map(t=>[t.module,t.source_sha256])),emptyObjects=Object.fromEntries(S.targets.map(t=>[t.module,null])),afterObjects={...emptyObjects,[V.module]:V.object};
 for(let j=0;j<3;j++){const stage={...stages[j]};delete stage.name;const receipt=A.accepted.stage_receipts[j],raw=JSON.stringify(sort(stage),null,2)+"\n";
  ck("exact whole saved stage "+j,eq(stage,V.saved_stage_records[j])&&!Object.hasOwn(stage,"name")&&H(raw).sha256===receipt.sha256&&stageBindings.records[j].sha256===receipt.sha256);
  ck("stage PASS without warnings "+j,stage.status==="PASS"&&stage.returncode===0&&stage.failure===null&&stage.warning_seen===false&&stage.timed_out===false&&stage.interrupted===false&&receipt.status==="PASS");
  ck("stage exact seven-source maps "+j,eq(stage.source_hashes_before,sourceMap)&&eq(stage.source_hashes_after,sourceMap));
  ck("stage same-object history "+j,eq(stage.object_hashes_before,j===0?emptyObjects:afterObjects)&&eq(stage.object_hashes_after,afterObjects));
  ck("stage same context and direct objects "+j,stage.dependency_context_sha256===C.dependency_context_sha256&&eq(stage.direct_dependency_bindings,Object.fromEntries(V.imports.map(m=>[m,V.direct_dependency_pins[m].object]))));
 }
 ck("literal group-v2 descriptor declaration",protocol.group_schema==="p196-verified-original-modules-receiving-v2"&&protocol.descriptor_frame_literal_from_baseline===true&&protocol.total_original_members===10&&protocol.total_descriptor_plus_member_addresses===11&&protocol.expected_output_additions===18);
 const descriptor=after.publish_group.slice(after.publish_group.indexOf("    descriptor = {"),after.publish_group.indexOf("    raw = json_bytes(descriptor)")),oldDescriptor=before.publish_group.slice(before.publish_group.indexOf("    descriptor = {"),before.publish_group.indexOf("    raw = json_bytes(descriptor)"));
 ck("whole publication descriptor mechanism literal",descriptor.length>1000&&descriptor===oldDescriptor);
 ck("unreceived actual origins remain null",ready.actual_carrier_commit===null&&ready.actual_descriptor_commit===null&&protocol.groups[0].actual_descriptor_origin===null&&protocol.groups[0].actual_carrier_commit===null);
 ck("author source-only operations",authority.source_author_original_log_reads===0&&authority.native_processes===0&&authority.accepted_proof_replays===0&&authority.original_archive_requests===0&&ready.payload_requests_by_author===0&&ready.ref_mutations===0);
 return {schema:"p196-width-eleven-receiver-author-checks-v1",passed:checks.length,failed:0,checks,complete_core_files:20,selected_modules:1,full_endpoints:2,selected_members:10,historical_provider_count:117,prospective_import_provider_count:118,receiver_blocks:26,literal_receiver_blocks:22,literal_validator_blocks:9,original_requests:0,artifact_requests:0,formal_parser_invocations:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,qualification:"Pure source and ordinary-data checks. No Python, Lean, receiver, old native process, original endpoint or opaque artifact was executed or read."};
}

function hydrateWidthElevenInputs(M,bodies,H){
 if(M.schema!=="p196-width-eleven-receiver-author-reference-inputs-v1"||M.references.length!==33)throw Error("Unexpected reference manifest");
 const I={current:{},baseline:{},transport:M.transport};
 for(const r of M.references){const s=bodies[r.key];if(typeof s!=="string"||JSON.stringify(H(s))!==JSON.stringify(r.pin))throw Error("Complete input identity "+r.key);if(/ORIGINAL_LOG|\.olean$|\.zip$|\.tar\.gz$/.test(r.path))throw Error("Nonordinary input");
  if(r.key.startsWith("current/"))I.current[r.key.slice(8)]=s;else if(r.key.startsWith("baseline/"))I.baseline[r.key.slice(9)]=s;else I[r.key]=s;
 }
 if(Object.keys(I.current).length!==20||Object.keys(I.baseline).length!==4)throw Error("Role count");
 return I;
}

export {checkWidthElevenReceiver,hydrateWidthElevenInputs};
