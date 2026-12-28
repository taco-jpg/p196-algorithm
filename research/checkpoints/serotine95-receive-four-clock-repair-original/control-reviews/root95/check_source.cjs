"use strict";
function checkFourReceiver(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),J=x=>JSON.stringify(sort(x),null,2)+"\n",pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;},F=p=>T[E.path_ids[p]],Z=p=>JSON.parse(F(p));
 for(const r of E.references)C("whole ordinary input "+r.id,pin(T[r.id],r.pin));
 const R=JSON.parse(T.contract),B=JSON.parse(T.binding),P=Z("RECEIVE_PLAN.json"),K=Z("cases/run-52323865770/CASE.json"),S=Z("STAGE_RECORD_BINDINGS.json"),D=Z("CONTROL_DELTA.json"),Q=JSON.parse(T.parsed_result),N=JSON.parse(T.accounting),U=JSON.parse(T.providers),s=F("receive_originals.py"),w=F("workflow_candidate.yml.txt");
 C("actual current source commit",E.core_metadata.sha===R.source_commit&&E.core_metadata.tree.sha===R.source_tree&&E.core_metadata.parents.length===1&&E.core_metadata.parents[0].sha===R.source_parent&&R.source_parent==="32ca80aa3252b44445fe91a92fb4e3806fe2f0ac");
 C("actual current prefix",E.core_path.chain[0].sha===R.source_tree&&E.core_path.leaf.sha===R.source_subtree&&E.core_tree.sha===R.source_subtree&&!E.core_tree.truncated);
 const leaves=new Map(E.core_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 C("all22 actual ordinary source leaves",R.current_source_files.length===22&&leaves.size===22&&R.current_source_files.every(p=>{const v=leaves.get(p.path);return v?.sha===p.git_blob&&v.size===p.bytes&&pin(F(p.path),p);}));
 C("binding matches current source",B.source_commit===R.source_commit&&B.source_tree===R.source_tree&&B.source_subtree===R.source_subtree&&R.reviewed_source_commit===R.source_commit);
 for(const[kind,now,old,frames,before,after]of [["receiver",s,T.baseline_receiver,D.receiver_frames,D.baseline.receiver_pin,D.current.receiver_pin],["workflow",w,T.baseline_workflow,D.workflow_frames,D.baseline.workflow_pin,D.current.workflow_pin]]){C(kind+" endpoint pins",pin(now,after)&&pin(old,before));let v=now;for(const f of [...frames].reverse()){C(kind+" frame "+f.before.slice(0,60),v.split(f.after).length-1===f.count);v=v.split(f.after).join(f.before);}C(kind+" complete inverse",v===old);}
 C("12 receiver2 workflow frames",D.receiver_frames.length===12&&D.workflow_frames.length===2);
 const blocks=x=>[...x.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)].map((m,i,a)=>({name:m[1],text:x.slice(m.index,i+1<a.length?a[i+1].index:x.indexOf("\nif __name__",m.index)).trim()})),nb=blocks(s),ob=blocks(T.baseline_receiver);
 C("only four26 callables change",nb.length===26&&eq(nb.filter(x=>x.text!==ob.find(y=>y.name===x.name)?.text).map(x=>x.name),D.changed_callable_names)&&D.literal_callable_names.length===22);
 C("14690 validator literal",F("validate_originals.py")===T.baseline_validator&&pin(T.baseline_validator,R.validator_pin)&&H(T.baseline_validator).bytes===14690);
 C("5290 stage literal",F("NativeGate.stage.py.txt")===T.baseline_stage&&pin(T.baseline_stage,D.current.stage_pin)&&H(T.baseline_stage).bytes===5290);
 C("current program plan pins",pin(s,R.receiver_pin)&&pin(w,R.workflow_pin)&&pin(F("RECEIVE_PLAN.json"),R.prepared_plan_pin));

 C("one group4modules9endpoints31members12stages",P.group_count===1&&P.selected_module_count===4&&P.full_endpoint_count===9&&P.selected_member_count===31&&K.providers.length===4&&K.providers.reduce((n,p)=>n+p.endpoints.length,0)===9&&Q.native_stage_count===12);
 C("full456 acceptance",Q.checks_passed===456&&Q.checks_failed===0&&Q.full_cohort_native_acceptance===true&&Q.accepted_module_count===4&&Q.accepted_endpoint_count===9&&N.accepted_modules===4&&N.accepted_endpoints===9);
 C("exact original identity",K.original.run_id===52323865770&&K.original.job_id===161825172236&&K.original.head==="6830ca35cab705ff9ffa8ddee1ac7bf67b0ba78a"&&K.original.run_attempt===1&&K.original.artifact_id===18063705293);
 C("original parser1/1/1 closed",K.original_parser_entry_accounting.original_acquisitions===1&&K.original_parser_entry_accounting.wrapper_entries===1&&K.original_parser_entry_accounting.generic_validator_entries===1&&K.original_terminal_latch==="CLOSED_SPENT1"&&K.saved_parser_latch==="CLOSED_SPENT1"&&N.all_original_parser_latches_closed===true);
 C("archive unrequested0",K.archive_latch.requests===0&&K.archive_latch.state==="UNREQUESTED0"&&K.archive_latch.owner==="Root95"&&K.archive_latch.maximum_requests===1&&N.archive_transfers===0);
 C("exact ZIP inner pins and limits",K.original.zip_bytes===11056801&&K.original.zip_sha256==="75ed25f43bfae856e82785742143f1b290a35ed8288397188f7c01ed496a9b93"&&K.original.tar_bytes===11094300&&K.original.tar_sha256==="01b6077e6c98fd993fb5116c593b78ff7b2891b0229c6185b4062f302371eb97"&&K.limits.max_zip_bytes===K.original.zip_bytes&&K.limits.max_tar_gzip_bytes===K.original.tar_bytes&&K.limits.max_zip_uncompressed_bytes===K.original.tar_bytes);
 C("exact object total6912280 cap3145008",K.limits.max_object_bytes===3145008&&K.providers.reduce((n,p)=>n+p.object.bytes,0)===6912280&&Math.max(...K.providers.map(p=>p.object.bytes))===3145008);
 const total=K.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes+H(J(p.accepted_record)).bytes,0)+S.serialized_record_pins.reduce((n,r)=>n+r.bytes,0)+3*K.limits.max_metadata_bytes;
 C("exact10212592 selected cap",total===10212592&&K.limits.max_selected_total_bytes===total&&K.limits.max_metadata_bytes===1048576);
 C("all126 historical objects",K.original_old_module_count===126&&Object.keys(K.expected_old_objects).length===126&&eq(K.expected_old_objects,Q.complete_expected_old_objects)&&U.providers.length===126&&U.providers.every(x=>eq(K.expected_old_objects[x.module],{bytes:x.object.bytes,sha256:x.object.sha256})));
 C("whole original scope",pin(F("cases/run-52323865770/ORIGINAL_SCOPE.json"),K.original_scope_pin)&&eq(Z("cases/run-52323865770/ORIGINAL_SCOPE.json"),K.original_scope));
 const known=new Map(U.providers.map(p=>[p.module,p])),members=[...Object.values(K.shared_member_paths)];
 for(let i=0;i<K.providers.length;i++){
  const p=K.providers[i],accepted=Q.accepted.find(a=>a.module===p.module),short=p.module.split(".").at(-1)+".lean.txt",inv=Q.full_type_inventory.modules.find(x=>x.module===p.module);
  C("accepted module record "+i,!!accepted&&eq(p.accepted_record,accepted)&&eq(p.object,accepted.object)&&eq(p.endpoints,accepted.endpoints)&&p.original_target_index===i+1);
  C("whole source audit origins "+i,pin(F("cases/run-52323865770/sources/"+short),p.source)&&pin(F("cases/run-52323865770/audits/"+short),p.audit)&&pin(F("cases/run-52323865770/sources/"+short),p.source_authority)&&pin(F("cases/run-52323865770/audits/"+short),p.audit_authority));
  C("all full raw imported types "+i,eq(p.full_type,inv)&&p.endpoints.every(ep=>p.full_type.raw_public_types[ep]===p.full_type.raw_expanded_types[ep]&&p.full_type.full_public_types[ep]===p.full_type.raw_public_types[ep].trim()));
  C("original topological dependency pairs "+i,Object.entries(p.direct_dependency_pins).every(([m,b])=>{const v=known.get(m);return !!v&&eq(b,{source:{bytes:v.source.bytes,sha256:v.source.sha256},object:{bytes:v.object.bytes,sha256:v.object.sha256}});}));
  C("seven members "+i,Object.keys(p.member_paths).length===7);members.push(...Object.values(p.member_paths));
  C("serialized accepted record "+i,pin(J(p.accepted_record),S.serialized_accepted_record_pins[i]));
  for(let j=0;j<3;j++){const r=p.saved_stage_records[j],q=Q.stages[3*i+j],name=String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j],saved=S.serialized_record_pins[3*i+j],without=Object.fromEntries(Object.entries(q).filter(([k])=>k!=="name"));C("strict original maps "+name,r.status==="PASS"&&eq(r,without)&&q.name===name&&r.module===p.module&&r.kind===["compile","replay","audit"][j]);C("exact receipt "+name,pin(J(r),saved)&&saved.name===name&&saved.sha256===accepted.stage_receipts[j].sha256);}
  known.set(p.module,p);
 }
 C("31 distinct members",members.length===31&&new Set(members).size===31&&Object.keys(K.shared_member_paths).length===3);
 C("receipt multipliers unchanged",s.split('"original_stage_receipts": 3 * len(verified)').length===3&&s.includes('"original_stage_receipts": 12,')&&D.batch_stage_count===12);

 C("one archive request persisted first",s.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)').length===2&&s.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<s.indexOf('with api("actions/artifacts/"'));
 C("no automatic retry",P.automatic_retry===false&&P.original_download_limit===1&&P.per_original_download_limit===1&&s.includes('"Existing receiving directory; no retry"'));
 C("token free signed redirect",s.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&s.includes('parsed.scheme == "https" and allowed'));
 C("immutable additive publication only",eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&P.forbidden_ref_mutation===true&&s.includes('require(tree_lookup(base_tree, path, cache) is None, "Receiving publication would overwrite")'));
 C("six exact freeze fields",s.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')&&P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 C("two distinct nonauthor reports",s.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&s.includes('require(len(reviewers) == 2, "Distinct Root and independent controls")'));
 C("current workflow paths and exclusions",w.includes("research/checkpoints/serotine95-receive-four-clock-repair-original/receive_originals.py receive")&&w.includes("persist-credentials: false")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task42.yml"));
 C("no premature retention or pool append",N.selected_provider_pool_append_performed===false&&N.permanent_git_object_custody_pending===true&&B.retention_performed===false&&B.prospective_selected_provider_count===130);
 C("no new native action",P.native_processes===0&&P.accepted_proof_replays===0&&B.native_processes===0&&E.operations.original_requests===0&&E.operations.archive_requests===0&&E.operations.native_processes===0);
 return{schema:"p196-four-clock-repair-root-focused-control-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,original_requests:0,archive_requests:0,native_processes:0};
}module.exports={checkFourReceiver};
