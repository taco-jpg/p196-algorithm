"use strict";
function checkCurrentReceiver(I,E,H,serde){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(n=>[n,x[n]])):x);
 const eq=(a,b)=>canon(a)===canon(b),J=JSON.parse,pin=(s,p)=>eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=I.files,R=J(I.refs.result.text),C=J(F["cases/run-52428315379/CASE.json"]),P=J(F["RECEIVE_PLAN.json"]),K=J(I.binding_files["binding/REVIEW_CONTRACT.json"]),D=J(F["CONTROL_DELTA.json"]),S=J(F["STAGE_RECORD_BINDINGS.json"]),U=J(I.refs["runtime/PROVIDER_UNION139.json"].text);
 ck("actual source",E.source.sha==="74d78da0ea4ef1f75e10a612f5e28f09805f3634"&&E.source.tree==="a5a9a718fd3a19113436e068cc7682a214494345"&&eq(E.source.parents,["d4e27c3ec745f4c09cc63de8ed27eed2cd4baa45"]));
 ck("actual binding",E.binding.sha==="941e4be029f692f63b3ec475240691187d2b9286"&&eq(E.binding.parents,[E.source.sha])&&K.reviewed_source_commit===E.source.sha);
 for(const[p,s]of Object.entries({...F,...I.binding_files})){const q=E.paths[(p.startsWith("binding/")?"":"core/")+p];ck("whole actual current file "+p,q.sha===H(s).git_blob&&q.size===H(s).bytes);}
 for(const[id,r]of Object.entries(I.refs)){ck("whole reference "+id,pin(r.text,r.pin));ck("actual reference origin "+id,E.refs[id].commit===r.origin.commit&&E.refs[id].path===r.origin.path&&E.refs[id].sha===r.pin.git_blob&&E.refs[id].size===r.pin.bytes);}
 const manifest=J(F["CORE_MANIFEST.json"]);ck("23-file nonrecursive manifest",manifest.files.length===23&&manifest.files.every(x=>pin(F[x.path],x)));
 function frames(label,before,after,fs){let s=before;for(const f of fs){const pos=[];for(let i=s.indexOf(f.before);i>=0;i=s.indexOf(f.before,i+f.before.length))pos.push(i);ck(label+" forward "+f.id,eq(pos,f.positions_before)&&pos.length===f.count);s=s.split(f.before).join(f.after);}ck(label+" full forward",s===after);s=after;for(const f of [...fs].reverse()){ck(label+" inverse "+f.id,f.positions_after.every(i=>s.slice(i,i+f.after.length)===f.after));for(const i of [...f.positions_after].reverse())s=s.slice(0,i)+f.before+s.slice(i+f.after.length);}ck(label+" full inverse",s===before);}
 frames("receiver",I.refs["baseline/receive_originals.py"].text,F["receive_originals.py"],D.receiver.frames);
 frames("workflow",I.refs["baseline/workflow_candidate.yml.txt"].text,F["workflow_candidate.yml.txt"],D.workflow.frames);
 ck("7+2 exact frames",D.receiver.frames.length===7&&D.workflow.frames.length===2);
 function blocks(s){const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));}
 const a=blocks(F["receive_originals.py"]),b=blocks(I.refs["baseline/receive_originals.py"].text);
 ck("25 functions21 literal",Object.keys(a).length===25&&eq(Object.keys(a).filter(n=>a[n]===b[n]),D.callable_comparison.literal_names)&&D.callable_comparison.literal_names.length===21);
 ck("four changed functions",eq(Object.keys(a).filter(n=>a[n]!==b[n]),["review_gate","publish_group","publish_batch","main"]));
 for(const name of ["validate_originals.py","NativeGate.stage.py.txt"])ck("literal "+name,F[name]===I.refs["baseline/"+name].text);
 ck("producer stage in actual runtime",I.refs["runtime/controller"].text.includes(F["NativeGate.stage.py.txt"]));
 ck("serializer literal",F["construction/serialization.cjs"]===I.refs["baseline/serialization"].text);
 const prior=J(I.refs["baseline-current-control"].text);ck("corrected reviewed baseline",prior.status==="PASS"&&prior.source_commit==="ee0e3ae54affaad16999e7042afcc192d054c4d8"&&prior.checks_failed===0);
 ck("exact saved339/0 result",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.checks_passed===339&&R.checks_failed===0&&R.accepted_module_count===2&&R.accepted_endpoint_count===4);
 ck("exact original identity",eq(R.identity,{head:"5ee98d3e782439abac399e43d775e4b6c41ad7b2",run_id:52428315379,job_id:162181232646,run_attempt:1}));
 ck("partial failure preserved",C.original_conclusion==="failure"&&C.full_cohort_acceptance_present===false&&eq(C.original_partition,R.partition)&&R.partition.failed.length===1&&R.partition.unattempted.length===5&&R.native_stage_count===7);
 ck("first two selected",C.providers.length===2&&eq(C.providers.map(x=>x.module),R.partition.accepted)&&C.providers.every((x,i)=>x.original_target_index===i+1));
 ck("full eight-target frozen scope",F["cases/run-52428315379/ORIGINAL_SCOPE.json"]===I.refs["actual-frozen-scope"].text&&eq(C.original_scope,J(I.refs["actual-frozen-scope"].text))&&C.original_scope.targets.length===8&&pin(I.refs["actual-frozen-scope"].text,C.original_scope_pin));
 ck("literal full type inventory",F["FULL_TYPE_INVENTORY.json"]===I.refs["runtime/FULL_TYPE_INVENTORY.json"].text);
 ck("one current archive identity",C.original.artifact_id===18105613703&&C.original.run_id===52428315379&&C.original.job_id===162181232646&&C.original.run_attempt===1&&C.original.head===R.identity.head&&C.original.zip_bytes===10833805&&C.original.zip_sha256==="3efc377987f4b60cbd22941c476f101da8965f2dd6cbcee2f530e67d39eadc08"&&C.original.tar_bytes===10869366&&C.original.tar_sha256==="3777d98f54ddca04187e1f7d2607e998adb27645b77254d27e92a82b89945a01");
 const cat=J(I.refs["artifact-metadata"].text),ar=(cat.artifacts||cat).find(x=>x.id===18105613703);
 ck("saved actual artifact catalog",ar&&!ar.expired&&ar.size_in_bytes===C.original.zip_bytes&&ar.digest==="sha256:"+C.original.zip_sha256&&ar.workflow_run.head_sha===C.original.head);
 ck("139 complete old providers",U.providers.length===139&&C.original_old_module_count===139&&Object.keys(C.expected_old_objects).length===139&&eq(C.expected_old_objects,R.complete_expected_old_objects));
 const available={};for(const p of U.providers){available[p.module]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:{bytes:p.object.bytes,sha256:p.object.sha256}};ck("old object "+p.module,eq(available[p.module].object,C.expected_old_objects[p.module]));}
 const selected=serde.stageRecords(I.refs.result.text).records.filter(x=>C.providers.some(p=>p.module===x.record.module));
 ck("6 receipts55 numeric tokens",selected.length===6&&selected.reduce((n,x)=>n+x.numbers.length,0)===55&&S.original_numeric_token_count===55);
 let known=0,direct=0,epCount=0;const names=[];
 for(const [i,p]of C.providers.entries()){
  const short=p.module.split(".").pop(),s=F["cases/run-52428315379/sources/"+short+".lean.txt"],audit=F["cases/run-52428315379/audits/"+short+".lean.txt"],record=R.accepted.find(x=>x.module===p.module);
  ck(short+" exact accepted record",eq(p.accepted_record,record)&&eq(C.original_accepted_records[i],record)&&eq(p.object,record.object)&&p.accepted_key===null);
  ck(short+" exact source audit",pin(s,p.source)&&pin(audit,p.audit)&&s===I.refs["target"+(i+1)+"/source"].text&&audit===I.refs["target"+(i+1)+"/audit"].text);
  ck(short+" full accepted interface",eq(p.full_type,R.full_type_inventory.modules.find(x=>x.module===p.module))&&eq(p.endpoints,p.full_type.endpoints));
  ck(short+" direct import list",eq(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),p.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const dep of p.imports){direct++;ck(short+" full pair "+dep,eq(p.direct_dependency_pins[dep],available[dep])&&eq(Object.keys(p.direct_dependency_pins[dep]).sort(),["object","source"]));}
  for(const ep of p.endpoints){epCount++;const raw=p.full_type.raw_public_types[ep],name=ep.split(".").pop(),start=s.indexOf("theorem "+name);
   ck("literal public type "+ep,start>=0&&s.slice(start+("theorem "+name).length,s.indexOf(":= by",start))===raw);
   ck("expanded audit and callers "+ep,p.full_type.raw_expanded_types[ep]===raw&&audit.includes(raw)&&audit.includes("exact "+ep+" "+p.full_type.argument_order[ep].join(" "))&&p.full_type.argument_order[ep].length===p.full_type.explicit_argument_counts[ep]);
   ck("accepted standard axioms "+ep,record.observed_axioms[ep].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  }
  for(const st of selected.filter(x=>x.record.module===p.module)){
   const receipt=record.stage_receipts.find(x=>x.name===st.name),sp=S.serialized_record_pins.find(x=>x.name===st.name);
   ck("saved whole receipt "+st.name,eq(st.record,p.saved_stage_records.find(x=>x.kind===st.record.kind))&&!Object.hasOwn(st.record,"name")&&st.record.status==="PASS"&&st.record.returncode===0);
   ck("exact receipt hash "+st.name,pin(st.serialized,sp)&&H(st.serialized).sha256===receipt.sha256&&receipt.status==="PASS");
   ck("object-only stage dependencies "+st.name,eq(st.record.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object]))));
   known+=H(st.serialized).bytes;
  }
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+H(serde.pyDump(record)).bytes;
  names.push(...Object.values(p.member_paths));available[p.module]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:p.object};
 }
 names.push(...Object.values(C.shared_member_paths));
 ck("three direct pairs four APIs17 members",direct===3&&epCount===4&&names.length===17&&new Set(names).size===17);
 ck("exact selected byte bound",known===4195290&&C.limits.max_selected_total_bytes===known+3*1048576&&C.limits.max_selected_total_bytes===7341018);
 ck("exact transfer caps",C.limits.max_zip_bytes===10833805&&C.limits.max_tar_gzip_bytes===10869366&&C.limits.max_object_bytes===2733016&&C.limits.max_total_uncompressed_bytes===134217728);
 ck("closed old original parser",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1");
 ck("archive unrequested0",C.archive_latch.owner==="Root95"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.archive_latch.state==="UNREQUESTED0");
 ck("one group2 modules4 endpoints",P.group_count===1&&P.selected_module_count===2&&P.full_endpoint_count===4&&P.selected_member_count===17&&eq(P.module_order,C.providers.map(x=>x.module)));
 ck("inactive six fields",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 for(const[p,v]of Object.entries(P.input_pins))ck("frozen input "+p,pin(F[p],v));
 ck("current code plan workflow pins",pin(F["receive_originals.py"],K.receiver_pin)&&pin(F["validate_originals.py"],K.validator_pin)&&pin(F["workflow_candidate.yml.txt"],K.workflow_pin)&&pin(F["RECEIVE_PLAN.json"],K.prepared_plan_pin));
 const prog=F["receive_originals.py"],wf=F["workflow_candidate.yml.txt"];
 const guards={
 "six activation fields":'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")',
 "two distinct reviewers":'require(len(reviewers) == 2, "Distinct non-author controls")',
 "author excluded":'report["reviewer"] != "Native117 /root/native117_retry"',
 "latch persisted first":'record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"',
 "single zip call":'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:',
 "regular tar only":'item.isfile() and not item.issparse() and not item.linkname',
 "additive writes":'require(tree_lookup(base_tree, path, cache) is None, "Receiving publication would overwrite")',
 "restricted APIs":'suffix in ("git/blobs", "git/trees", "git/commits")',
 "failure retained":'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"',
 "attempt1":'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'
 };for(const[n,s]of Object.entries(guards))ck("guard "+n,prog.includes(s));
 ck("one download no native or refs",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0&&prog.split('with api("actions/artifacts/"').length===2);
 ck("workflow push-only preflight retains failure evidence",wf.includes("  push:\n")&&!wf.includes("workflow_dispatch")&&wf.includes("persist-credentials: false")&&wf.includes("python3 -m py_compile")&&wf.includes("if: always()"));
 return{schema:"root95-task51-high-family-current-control-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Current source and saved ordinary data only. No receiver, validator, native, original, transcript parser, archive or old suite executed."};
}
module.exports={checkCurrentReceiver};
