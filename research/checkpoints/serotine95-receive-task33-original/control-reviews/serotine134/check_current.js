const checkCurrent = function checkCurrent(I,B,H){
 const checks=[],failures=[],C=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)failures.push(name);};
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b)),P=k=>JSON.parse(B[k]),T=k=>B[k],pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const pin=(n,t,p)=>C(n,eq(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 const count=(s,x)=>s.split(x).length-1,has=(n,s,x)=>C(n,s.includes(x)),seteq=(a,b)=>eq([...a].sort(),[...b].sort());
 const pyjson=x=>(JSON.stringify(sorted(x),null,2)+"\n").replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));};
 const plan=P("current/RECEIVE_PLAN.json"), c=P("current/cases/run-52270398887/CASE.json"),p=c.providers[0],delta=P("current/CONTROL_DELTA.json"),fb=P("current/FUNCTION_BINDINGS.json"),bind=P("binding"),contract=P("bound_contract");
 const receiver=T("current/receive_originals.py"),validator=T("current/validate_originals.py"),wf=T("current/workflow_candidate.yml.txt"),stage=T("current/NativeGate.stage.py.txt");
 const before=T("external/baseline_receive_originals.py"),oldwf=T("external/baseline_workflow_candidate.yml.txt"),rb=blocks(receiver),bb=blocks(before);
 const result=P("external/original_result"),accepted=P("external/accepted_authority"),ai=P("external/actual_input"),recovery=P("external/original_recovery"),union=P("external/existing_provider_union"),genuine=P("external/source_genuine_0"),sb=P("current/STAGE_RECORD_BINDINGS.json"),scope=P("external/original_scope"),artifact=P("current/ARTIFACT_METADATA.json").artifacts;
 const source=T("external/source_origin_0"),audit=T("external/audit_origin_0"),producer=T("external/source_packet");
 for(const [k,r]of Object.entries(I.references))pin("complete ordinary reference "+k,T(k),r);
 for(const [k,r]of Object.entries(I.actual_metadata))if(r.body)pin("complete Git metadata "+k,r.body,r.pin);
 const meta=JSON.parse(I.actual_metadata.meta.body),bt=JSON.parse(I.actual_metadata["bound-meta"].body),am=JSON.parse(I.actual_metadata["author-meta"].body),fm=JSON.parse(I.actual_metadata["final-meta"].body),tree=JSON.parse(I.actual_metadata["core-subtree"].body);
 C("actual current source identity",meta.sha===I.source_commit&&meta.tree.sha===bind.source_tree&&meta.parents.length===1&&meta.parents[0].sha===bind.source_parent);
 C("bound metadata sole current source parent",bt.sha===I.binding_commit&&bt.parents.length===1&&bt.parents[0].sha===I.source_commit);
 C("author and receipt-only final continuity",am.parents.length===1&&am.parents[0].sha===I.binding_commit&&fm.sha===I.author_final&&fm.parents.length===1&&fm.parents[0].sha===am.sha);
 C("actual core subtree complete",tree.sha===bind.source_subtree&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===18);
 C("core actual exact eighteen additions",I.actual_metadata["source-diff"].projection.files.length===18&&I.actual_metadata["source-diff"].projection.files.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/")));
 C("binding exact six additions only",I.actual_metadata["bound-diff"].projection.files.length===6&&I.actual_metadata["bound-diff"].projection.files.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/binding/")));
 C("author ten documentary additions only",I.actual_metadata["author-diff"].projection.files.length===10&&I.actual_metadata["author-diff"].projection.files.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/author_checks/")));
 C("author final one receipt addition only",eq(I.actual_metadata["final-diff"].projection.files,[{path:I.source_prefix+"/PUBLICATION_READBACK.json",sha:H(T("author_receipt")).git_blob,status:"added"}]));
 for(const [path,r]of Object.entries(bind.files)){
   const f=tree.tree.find(x=>x.path===path),d=I.actual_metadata["source-diff"].projection.files.find(x=>x.path===I.source_prefix+"/"+path);
   C("current actual leaf "+path,!!f&&!!d&&f.type==="blob"&&f.mode==="100644"&&f.sha===r.git_blob&&f.size===r.bytes&&d.sha===r.git_blob);
   pin("current binding pin "+path,T("current/"+path),r);
 }
 C("saved actual commit equals independently retrieved metadata",eq(P("binding_actual_commit"),meta));
 C("saved exact source diff inventory",eq(P("binding_actual_diff").map(x=>[x.path,x.after.type,x.after.sha,x.after.size]).sort(),tree.tree.filter(x=>x.type==="blob").map(x=>[I.source_prefix+"/"+x.path,x.type,x.sha,x.size]).sort()));
 C("source binding remains unarmed",bind.ready_to_activate===false&&bind.source_author==="V1 /root/v1_minimal_review"&&bind.source_commit===I.source_commit&&bind.two_distinct_non_author_controls_required===true);
 C("current bound report schema and source",contract.report_schema==="p196-one-bundle-task33-receiver-control-review-v1"&&contract.reviewed_source_commit===I.source_commit&&contract.author===bind.source_author);
 for(const [field,text]of [["receiver_pin",receiver],["validator_pin",validator],["workflow_pin",wf],["prepared_plan_pin",T("current/RECEIVE_PLAN.json")]]){pin("bound contract "+field,text,contract[field]);pin("source binding "+field,text,bind[field]);}
 C("prepared plan unarmed six bindings",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 for(const [path,pinval]of Object.entries(plan.input_pins))pin("prepared input "+path,T("current/"+path),pinval);
 C("exact eight prepared inputs",Object.keys(plan.input_pins).length===8);
 function frames(label,old,current,fr,n){
  C(label+" exact frame count",fr.length===n);let f=old;
  fr.forEach((r,i)=>{C(label+" forward occurrence "+i,count(f,r.before)===r.count);f=f.split(r.before).join(r.after);});
  C(label+" entire forward equality",f===current);let inv=current;
  [...fr].reverse().forEach((r,i)=>{C(label+" inverse occurrence "+i,count(inv,r.after)===r.count);inv=inv.split(r.after).join(r.before);});
  C(label+" entire inverse equality",inv===old);
 }
 frames("receiver",before,receiver,delta.receiver.replacements,14);frames("workflow",oldwf,wf,delta.workflow.replacements,2);
 pin("baseline receiver authority",before,delta.receiver.baseline);pin("current receiver delta authority",receiver,delta.receiver.current);
 pin("baseline workflow authority",oldwf,delta.workflow.baseline);pin("current workflow delta authority",wf,delta.workflow.current);
 C("whole validator literal",validator===T("external/baseline_validate_originals.py"));
 pin("validator literal pin",validator,delta.validator);
 C("all twenty-six whole callable names",seteq(Object.keys(rb),Object.keys(bb))&&Object.keys(rb).length===26&&fb.receiver_blocks.length===26);
 const changed=Object.keys(rb).filter(k=>rb[k]!==bb[k]);
 C("exact four changed complete blocks",seteq(changed,["review_gate","publish_group","publish_batch","main"])&&seteq(changed,fb.changed_receiver_blocks));
 C("twenty-two complete callable bodies literal",Object.keys(rb).length-changed.length===22);
 for(const f of fb.receiver_blocks){pin("whole current callable "+f.name,rb[f.name],f.current);pin("whole baseline callable "+f.name,bb[f.name],f.baseline);C("callable literal classification "+f.name,(rb[f.name]===bb[f.name])===f.literal);}
 const start=producer.indexOf("    def stage("),end=producer.indexOf("\n    def ",start+1);
 C("current original stage extracted byte literally",start>=0&&end>start&&producer.slice(start,end+1)===stage);
 pin("strict original stage pin",stage,sb.original_stage.extracted_pin);
 has("producer stores unnamed receipt before marker",stage,'record("stages/"+name+".json",receipt)');
 C("producer marker name only after disk receipt",stage.indexOf('record("stages/"+name+".json",receipt)')<stage.indexOf('json.dumps({"name":name,**receipt})'));
 has("producer actual serialization",producer,'json.dumps(value,indent=2,sort_keys=True)+"\\n"');
 C("one selected provider four endpoints ten members",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===4&&plan.selected_member_count===10&&c.providers.length===1&&p.endpoints.length===4&&c.selected_member_count===10);
 C("unchanged group descriptor schema",plan.descriptor_schema==="p196-verified-original-modules-receiving-v2");
 C("exact selected module and no old rebuild",eq(plan.module_order,[p.module])&&plan.native_processes===0&&plan.accepted_proof_replays===0&&!union.order.includes(p.module));
 C("archive limit and closed original channels",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
 C("formal result is saved full native success",result.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&result.transcript_valid===true&&result.checks_passed===150&&result.checks_failed===0&&result.native_stage_count===3&&result.accepted_module_count===1&&result.accepted_endpoint_count===4);
 C("formal fixed counts",eq(result.fixed_counts,{modules:1,endpoints:4,native_stages:3,retained_providers:124,prospective_modules:125}));
 C("full original accepted partition retained",eq(c.original_partition,result.partition)&&eq(result.partition,{accepted:[p.module],failed:[],incomplete_unaccepted:[],unattempted:[]})&&c.full_cohort_acceptance_present===true&&c.original_conclusion==="success");
 C("accepted literal provider authority",eq(c.original_accepted_records,accepted.map(x=>x.accepted_record))&&eq(result.accepted,accepted.map(x=>x.accepted_record))&&eq(p.accepted_record,accepted[0].accepted_record));
 C("actual input contains no original log body",ai.log===null);
 C("actual input frozen scope same exact object",eq(ai.scope,scope)&&eq(c.original_scope,scope));
 C("scope complete original selection counts",scope.targets.length===1&&scope.targets[0].module===p.module&&scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===124);
 C("scope source packet and head",scope.source_commit===c.original_source_packet_commit&&p.accepted_record.source_commit===c.original.head&&p.accepted_record.original_source_packet_commit===c.original_source_packet_commit);
 C("saved identity equals current exact original",eq(result.identity,{run_id:c.original.run_id,job_id:c.original.job_id,run_attempt:c.original.run_attempt,head:c.original.head})&&c.original.run_id===52270398887&&c.original.job_id===161645683161&&c.original.run_attempt===1&&c.original.head==="435c4dada5593f9a348c20cdec667121bde1ce39");
 C("recovery original channels spent exactly once",recovery.original_requests===1&&recovery.formal_parser_invocations===1&&recovery.archive_requests===0&&recovery.do_not_reacquire_or_reparse_original===true);
 C("recovery object custody still pending",recovery.retained_portable_providers===124&&recovery.new_object_custody_pending===true&&eq(recovery.new_object,p.object));
 const art=artifact.filter(x=>x.id===c.original.artifact_id);
 C("unique authorized original artifact metadata",art.length===1&&c.original.artifact_id===18038643782&&art[0].expired===false&&art[0].name===c.original.artifact_name&&art[0].size_in_bytes===c.original.zip_bytes&&art[0].digest==="sha256:"+c.original.zip_sha256&&art[0].workflow_run.id===c.original.run_id&&art[0].workflow_run.head_sha===c.original.head);
 C("inner bundle independent result and recovery pins",result.original_inner_bundle.bytes===c.original.tar_bytes&&result.original_inner_bundle.sha256===c.original.tar_sha256&&result.original_inner_bundle.member===c.original.tar_member&&eq(result.original_inner_bundle,recovery.inner_bundle));
 C("exact ZIP and tar limits",c.original.zip_bytes===9166778&&c.original.tar_bytes===9188053&&c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes);
 C("strict remaining caps",c.limits.max_metadata_bytes===1048576&&c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_object_bytes===1840280&&c.limits.max_object_bytes===p.object.bytes);
 const old=Object.fromEntries(union.providers.map(x=>[x.module,pair(x.object)]));
 C("complete original124 object context",union.providers.length===124&&union.provider_count===124&&union.source_object_files===248&&eq(old,c.expected_old_objects)&&eq(old,result.complete_expected_old_objects));
 for(const row of union.providers)C("original object map "+row.module,eq(c.expected_old_objects[row.module],pair(row.object)));
 const modulePath=p.module.replaceAll(".","/"), paths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 C("exact selected original target index and seven paths",p.original_target_index===1&&eq(paths,p.member_paths));
 C("exact three shared paths",eq(c.shared_member_paths,{artifact_bindings:"artifact-bindings.json",dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json"}));
 C("all ten selected paths distinct and safe",new Set([...Object.values(paths),...Object.values(c.shared_member_paths)]).size===10&&[...Object.values(paths),...Object.values(c.shared_member_paths)].every(x=>!x.startsWith("/")&&!x.split("/").some(y=>y===".."||y==="."||y==="")&&!x.includes("\\\\")&&!x.includes("\u0000")));
 const imports=[...source.matchAll(/^import ([^\n\r]+)/gm)].map(x=>x[1]);
 C("direct imports exact source, scope, case",eq(imports,p.imports)&&eq(imports,scope.targets[0].imports)&&seteq(imports,Object.keys(p.direct_dependency_pins)));
 for(const dep of imports){const row=union.providers.find(x=>x.module===dep);C("same source/object direct dependency "+dep,!!row&&eq(p.direct_dependency_pins[dep],{source:pair(row.source),object:pair(row.object)}));}
 for(const role of ["source","audit"]){const t=role==="source"?source:audit,auth=p[role+"_authority"];pin("original "+role+" bytes",t,p[role]);C("full original "+role+" authority",eq(auth,I.references["external/"+role+"_origin_0"]));C("same compiled "+role+" text",t===T("external/compiled_"+role+"_copy"));C("same receiver "+role+" text",t===T("current/cases/run-52270398887/"+(role==="source"?"sources":"audits")+"/OneSixFourteenEightReturnObstruction.lean.txt"));}
 C("actual current source versus original audit authority",p.source_authority.commit==="945e5025f6cafffe41df2937b1894415dec7ef9a"&&p.audit_authority.commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2"&&genuine.source_origin_commit===p.source_authority.commit&&genuine.audit_origin_commit===p.audit_authority.commit);
 C("genuine exact four numeric imported types",genuine.schema==="p196-independent-source-api-review-v1"&&genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.explicit_imported_types===4&&genuine.checks_failed===0&&eq(genuine.endpoints,p.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("all complete genuine and receiver "+key,eq(genuine[key],p.full_type[key]));
 const auditExamples=[...audit.matchAll(/^example([\s\S]*?):= by\n([\s\S]*?)(?=\n\n|$)/gm)];
 C("four complete imported examples",auditExamples.length===4);
 p.endpoints.forEach((ep,i)=>{
  const name=ep.split(".").at(-1),at=source.indexOf("theorem "+name),from=at+("theorem "+name).length,to=source.indexOf(":= by",from),raw=source.slice(from,to),t=p.full_type;
  C("literal raw source type "+name,at>=0&&raw===t.raw_public_types[ep]);
  C("literal complete trimmed source type "+name,raw.trim()===t.full_public_types[ep]);
  C("literal raw imported type "+name,auditExamples[i]?.[1]===t.raw_expanded_types[ep]);
  C("literal trimmed imported type "+name,auditExamples[i]?.[1].trim()===t.full_expanded_types[ep]);
  C("exact explicit imported caller "+name,auditExamples[i]?.[2].trim()==="exact "+ep+" "+t.argument_order[ep].join(" ")&&t.argument_order[ep].length===t.explicit_argument_counts[ep]&&t.explicit_argument_counts[ep]===[7,8,9,9][i]);
  C("raw type byte count "+name,H(raw).bytes===[181,192,220,218][i]);
  C("saved observed standard axioms "+name,eq(p.accepted_record.observed_axioms[ep],["Classical.choice","Quot.sound","propext"]));
 });
 C("all four type map exact endpoint domains",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>seteq(Object.keys(p.full_type[k]),p.endpoints)));
 const sh=Object.fromEntries(scope.targets.map(x=>[x.module,x.source_sha256])),after={[p.module]:p.object},direct=Object.fromEntries(Object.entries(p.direct_dependency_pins).map(([k,v])=>[k,v.object]));
 let receiptBytes=0;
 p.saved_stage_records.forEach((s,i)=>{
  const name="01-"+["compile","replay","audit"][i],marker=result.stages[i],without={...marker};delete without.name;
  C("only marker name removed "+name,marker.name===name&&eq(s,without)&&!Object.hasOwn(s,"name"));
  const raw=pyjson(s),pinval=H(raw);receiptBytes+=pinval.bytes;
  C("reconstructed original receipt SHA "+name,pinval.sha256===p.accepted_record.stage_receipts[i].sha256&&pinval.sha256===result.stage_record_bindings[i].receipt_sha256);
  pin("reconstructed exact bytes and Git "+name,raw,sb.serialized_record_pins[i]);
  C("original stage success flags "+name,s.kind===["compile","replay","audit"][i]&&s.module===p.module&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.timed_out===false&&s.interrupted===false&&s.warning_seen===false);
  C("original exact source maps "+name,eq(s.source_hashes_before,sh)&&eq(s.source_hashes_after,sh));
  C("original same object maps "+name,eq(s.object_hashes_before,i?after:{[p.module]:null})&&eq(s.object_hashes_after,after));
  C("original stage context and dependencies "+name,s.dependency_context_sha256===c.dependency_context_sha256&&eq(s.direct_dependency_bindings,direct));
  const lean=s.environment.LEAN_SYSROOT+"/bin/lean",cmd=i===0?[lean,...c.runtime.flags,"-o",modulePath+".olean",modulePath+".lean"]:i===1?[p.accepted_record.checker.path,"-v",p.module]:[lean,...c.runtime.flags,"ImportedAudit1.lean"];
  C("official original command "+name,eq(s.command,cmd)&&s.cwd===c.runtime.context_path);
  C("original environment "+name,s.environment.LEAN_PATH===c.runtime.context_path&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.environment.LC_ALL==="C");
  C("original finite single cpu bounds "+name,s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&Number.isFinite(s.elapsed_seconds)&&s.elapsed_seconds>=0&&s.elapsed_seconds<=1200&&Number.isFinite(s.aggregate_wall_seconds)&&s.aggregate_wall_seconds>=s.elapsed_seconds&&s.aggregate_wall_seconds<=1200);
  C("original log hash only "+name,/^[0-9a-f]{64}$/.test(s.log_sha256));
 });
 C("saved receipt rows exact",eq(sb.bindings,result.stage_record_bindings)&&eq(sb.accepted_receipts,p.accepted_record.stage_receipts));
 C("derived selected aggregate cap",p.source.bytes+p.audit.bytes+p.object.bytes+H(pyjson(p.accepted_record)).bytes+receiptBytes===1875550&&1875550+3*1048576===c.limits.max_selected_total_bytes);
 C("correct three receipts at both per-group sites",count(receiver,'"original_stage_receipts": 3 * len(verified)')===2&&count(rb.publish_batch,'"original_stage_receipts": 3')===1);
 C("no canonical authority invented",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null&&p.accepted_record.ledger_written===false&&p.accepted_record.canonical_verifier_invoked===false);
 C("official strict four flags",eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200&&p.accepted_record.checker.sha256===c.runtime.checker_sha256);
 const guards=[
 ["review_gate","FROZEN_ONE_ORIGINAL_RECEIVE"],["review_gate",'config["prepared_plan_sha256"]'],["review_gate",'[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'],
 ["review_gate",'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'],
 ["review_gate",'report["source_commit"] == source'],["review_gate",'report["reviewer"] != "V1 /root/v1_minimal_review"'],["review_gate",'len(reviewers) == 2'],
 ["review_gate",'case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'],
 ["api",'(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))'],["api",'suffix in ORIGINAL_ZIPS'],
 ["api",'not parsed.username and not parsed.password and parsed.port in (None, 443)'],["api",'headers={"User-Agent": SAFE_HEADERS["User-Agent"]}'],
 ["receive",'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})'],
 ["receive",'STATE["original_download_requests"] <= 1'],["receive",'len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]'],
 ["receive",'len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]'],
 ["receive",'len({item.filename for item in infos}) == len(infos)'],["receive",'not item.flag_bits & 1'],
 ["receive",'len(regular) == 1'],["receive",'item.isfile() and not item.issparse() and not item.linkname'],
 ["receive",'item.offset_data + item.size <= uncompressed_size'],["receive",'set(members) == set(wanted)'],
 ["receive",'verified = validator.validate_original_members(case, members)'],
 ["publish_files",'tree_lookup(base_tree, path, cache) is None'],["publish_files",'[p["sha"] for p in actual["parents"]] == [parent]'],
 ["publish_files",'leaf["sha"] == pins(raw)["git_blob"] and leaf["size"] == len(raw)'],
 ["publish_group",'"schema": "p196-verified-original-modules-receiving-v2"'],["publish_group",'"canonical_keys": {module: None for module in verified}'],
 ["main",'members, verified, work = receive(case, validator)'],["main",'parent = publish_group(config, case, members, verified, work, parent)'],
 ["main",'"FAILED_NO_AUTOMATIC_RETRY"'],["main",'group[key] = pins(path.read_bytes())']
 ];guards.forEach(([name,x],i)=>has("current protocol guard "+i+" "+name,rb[name],x));
 C("latch persistence strictly precedes only archive call",count(receiver,'with api("actions/artifacts/"')===1&&rb.receive.indexOf('record_state()')<rb.receive.indexOf('with api("actions/artifacts/"'));
 C("publication follows full validation",rb.main.indexOf("receive(case, validator)")<rb.main.indexOf("publish_group(")&&rb.receive.indexOf("validate_original_members")<rb.receive.indexOf('return members, verified, work'));
 C("retained path controls and immutable writer",rb.relative.includes('".." not in path.parts')&&rb.write_new.includes('"xb"')&&rb.record_state.includes('path.replace(OUT / "CUSTODY.json")'));
 C("ref mutations and native processes absent",!receiver.includes('api_json("git/refs')&&!receiver.includes('api("git/refs')&&!receiver.includes("subprocess.Popen")&&count(receiver,"subprocess.")===2);
 C("forbidden prior workflows explicit",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task32.yml")&&eq(plan.forbidden_active_workflows,contract.forbidden_active_workflows));
 for(const text of ["fetch-depth: 0","persist-credentials: false","cancel-in-progress: false","if: always()","timeout --signal=TERM --kill-after=10s 600","ulimit -v 1048576","ulimit -t 180","python3 -m py_compile"])has("workflow guard "+text,wf,text);
 C("workflow no Lean or ref command",!wf.includes("lake ")&&!wf.includes("lean ")&&!wf.includes("git push")&&count(wf,"uses: actions/upload-artifact@v4")===1);
 const vg=["stage == saved[0]","Exact historical context membership","Direct accepted dependency identity","Original same-object stages","Original axiom contract","No invented canonical key","Exact accepted source/audit bytes","Exact original object","Official original command","Original environment key set","Original resource limits","Original bounded clock","Exact selected original member set"];
 vg.forEach(x=>has("literal validator obligation "+x,validator,x));
 C("accepted authority exact source and audit origins",eq(accepted[0].source_origin,p.source_authority)&&eq(accepted[0].audit_origin,p.audit_authority));
 C("accepted authority full type inventory",eq(accepted[0].full_type_inventory,p.full_type)&&eq(accepted[0].imports,p.imports));
 C("accepted authority stage metadata literal",eq(accepted[0].original_stage_records,result.stages)&&eq(accepted[0].original_stage_record_bindings,result.stage_record_bindings));
 C("accepted authority pending carrier remains explicit",accepted[0].received_carrier===null&&accepted[0].acceptance_kind==="ORIGINAL_STANDALONE_NATIVE_ACCEPTANCE");
 C("scope source/audit exact original authorities",scope.targets[0].source_origin_commit===p.source_authority.commit&&scope.targets[0].source_origin_path===p.source_authority.path&&scope.targets[0].audit_origin_commit===p.audit_authority.commit&&scope.targets[0].audit_origin_path===p.audit_authority.path);
 C("source and audit retain full current pin triple",scope.targets[0].source_bytes===p.source.bytes&&scope.targets[0].source_sha256===p.source.sha256&&scope.targets[0].source_git_blob===p.source.git_blob&&scope.targets[0].audit_bytes===p.audit.bytes&&scope.targets[0].audit_sha256===p.audit.sha256&&scope.targets[0].audit_git_blob===p.audit.git_blob);
 C("actual source diff rows are additions",P("binding_actual_diff").every(x=>x.status==="ADD"&&x.before===null&&x.after.mode==="100644"&&x.after.type==="blob"));
 C("eight current admission argument maps match frozen scope",eq(scope.targets[0].argument_order,p.full_type.argument_order)&&eq(scope.targets[0].explicit_argument_counts,p.full_type.explicit_argument_counts)&&scope.targets[0].explicit_imported_types===4);
 const ar=P("author_report"),receipt=P("author_receipt");
 C("author evidence explicitly attributed",ar.source_checks_passed===409&&ar.binding_checks_passed===53&&ar.checks_failed===0&&ar.source_commit===I.source_commit&&ar.source_author===bind.source_author);
 C("author final readback current core and no custody",receipt.source_commit===I.source_commit&&receipt.binding_commit===I.binding_commit&&receipt.actual_payload_custody_performed===false&&receipt.ready_to_activate===false&&receipt.whole_returned_mjs_result.total_checks_passed===508);
 C("all reviewer operations source-only",Object.values(I.operations).every(x=>x===0));
 return{schema:"p196-r134-task33-receiver-current-checks-v1",source_commit:I.source_commit,binding_commit:I.binding_commit,author_final:I.author_final,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,reference_count:Object.keys(I.references).length,reference_bytes:Object.values(I.references).reduce((a,x)=>a+x.bytes,0),operations:I.operations};
};
