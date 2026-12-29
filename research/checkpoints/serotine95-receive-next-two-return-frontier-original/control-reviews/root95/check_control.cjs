function verifyNextTwoReceiverControl(input,H){
 const rows=[],check=(id,ok)=>rows.push({id,ok:!!ok}),f=input.files;
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),read=k=>JSON.parse(f[k]);
 const py=x=>JSON.stringify(sort(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
 const pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),pair=p=>({bytes:p.bytes,sha256:p.sha256});
 for(const r of input.references)check("held_pin:"+r.key,eq(H(f[r.key]),r.pin));
 const P="research/checkpoints/serotine95-receive-next-two-return-frontier-original";
 const source="ee0e3ae54affaad16999e7042afcc192d054c4d8",plan=read("RECEIVE_PLAN.json"),binding=read("binding/ACTUAL_SOURCE_BINDING.json"),contract=read("binding/REVIEW_CONTRACT.json"),git=read("git_authority");
 const c=read("cases/run-52415921890/CASE.json"),delta=read("CONTROL_DELTA.json"),r=read("original_result"),execution=read("original_execution"),inventory=read("FULL_TYPE_INVENTORY.json"),srb=read("STAGE_RECORD_BINDINGS.json");
 const rx=f["receive_originals.py"],validator=f["validate_originals.py"],wf=f["workflow_candidate.yml.txt"],authority=read("INPUT_AUTHORITY.json");
 check("actual_source",git.source.sha===source&&git.source.tree.sha===binding.source_tree&&eq(git.source.parents.map(x=>x.sha),["f84f59ec019c4224861a5f13a8212fdd7dbcb5fc"]));
 check("actual_binding",git.binding.sha==="45ab1226ad20a95f6b1cd2e34a5eb37820cc28ce"&&eq(git.binding.parents.map(x=>x.sha),[source]));
 check("actual_author_final",eq(git.author.parents.map(x=>x.sha),[git.binding.sha])&&eq(git.final.parents.map(x=>x.sha),[git.author.sha])&&git.final.sha==="d4da9ddae839abf2864bf8de3dc76f487ae3f862"&&git.final_path.leaf.sha==="42ed63bca765a4769016adb1cecb37052fb0528a");
 for(const q of binding.source_files){const key=q.path.slice(P.length+1),p=H(f[key]),leaf=git.leaves.find(x=>x.path===q.path)?.leaf;check("actual_leaf:"+key,eq(p,pin3(q))&&leaf?.sha===p.git_blob&&leaf.size===p.bytes);}
 for(const [key,p] of Object.entries(plan.input_pins))check("plan_input:"+key,eq(H(f[key]),p));
 for(const [file,field] of [["receive_originals.py","receiver_pin"],["validate_originals.py","validator_pin"],["workflow_candidate.yml.txt","workflow_pin"],["RECEIVE_PLAN.json","prepared_plan_pin"]])check("contract_pin:"+file,eq(H(f[file]),contract[field])&&eq(contract[field],binding[field]));
 for(const [kind,file] of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  let old=f[file];for(const q of [...delta[kind].frames].reverse()){check("inverse_count:"+kind+":"+q.id,old.split(q.after).length-1===q.count);old=old.split(q.after).join(q.before);}
  check("baseline_pin:"+kind,eq(H(old),delta[kind].before_pin));let now=old;
  for(const q of delta[kind].frames){check("forward_count:"+kind+":"+q.id,now.split(q.before).length-1===q.count);now=now.split(q.before).join(q.after);}
  check("full_delta:"+kind,now===f[file]&&eq(H(now),delta[kind].after_pin));
 }
 check("literal_validator",eq(H(validator),delta.validator.pin)&&delta.validator.literal===true);
 check("literal_stage",eq(H(f["NativeGate.stage.py.txt"]),delta.producer_stage.pin)&&f.controller.includes(f["NativeGate.stage.py.txt"]));
 check("current_source_contract",contract.reviewed_source_commit===source&&contract.author==="Native117 /root/native117_retry"&&contract.two_distinct_non_author_reviewers_required===true&&binding.core_whole_readback_count===21);
 check("inactive_plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 check("fixed_counts",plan.group_count===1&&plan.selected_module_count===2&&plan.full_endpoint_count===3&&plan.selected_member_count===17&&c.providers.length===2&&c.original_old_module_count===138);
 check("original_tuple",eq([c.original.run_id,c.original.job_id,c.original.run_attempt,c.original.head,c.original.artifact_id],[52415921890,162139352668,1,"7f27361d57a6f8cad0c08f052a739d0d474af96f",18101220754]));
 check("formal_native_result",r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&r.transcript_valid===true&&r.full_cohort_native_acceptance===true&&r.checks_passed===252&&r.checks_failed===0&&r.accepted_module_count===2&&r.accepted_endpoint_count===3&&r.native_stage_count===6);
 check("closed_original_parser",execution.actual_original_requests===1&&execution.actual_parser_invocations===1&&execution.artifact_archive_requests===0&&c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
 check("archive_unrequested",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 check("scope_literal",f["cases/run-52415921890/ORIGINAL_SCOPE.json"]===f.saved_scope&&eq(c.original_scope,read("saved_scope"))&&eq(c.original_scope_pin,H(f.saved_scope)));
 check("type_inventory",eq(inventory,r.full_type_inventory));
 check("138_original_objects",eq(c.expected_old_objects,r.complete_expected_old_objects)&&Object.keys(c.expected_old_objects).length===138);
 check("partition",eq(c.original_partition,r.partition)&&c.full_cohort_acceptance_present===true&&c.original_conclusion==="success");
 check("all_accepted_records",eq(c.original_accepted_records,r.accepted));
 check("input_authority",eq(authority.accepted_authority,r.accepted_authority)&&eq(authority.external_accounting,execution)&&authority.result_origin.sha256===H(f.original_result).sha256);
 const arts=read("saved_artifacts"),art=(arts.artifacts||arts).find(x=>x.id===18101220754);
 check("saved_artifact",art.size_in_bytes===c.original.zip_bytes&&art.digest==="sha256:"+c.original.zip_sha256&&art.expired===false);
 check("inner_bundle",c.original.tar_member===r.original_inner_bundle.member&&c.original.tar_bytes===r.original_inner_bundle.bytes&&c.original.tar_sha256===r.original_inner_bundle.sha256);
 const available=Object.fromEntries(read("provider_union").providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 let direct=0,known=0;const receipts=[];
 for(const [i,p] of c.providers.entries()){
  const short=p.module.split(".").pop()+".lean.txt",src=f["cases/"+c.case_id+"/sources/"+short],audit=f["cases/"+c.case_id+"/audits/"+short];
  check("provider_index:"+i,p.original_target_index===i+1&&p.module===plan.module_order[i]);
  check("source_audit:"+i,eq(H(src),p.source)&&eq(H(audit),p.audit));
  check("accepted_record:"+i,eq(p.accepted_record,r.accepted[i])&&eq(p.object,r.accepted[i].object));
  check("four_complete_types:"+i,eq(p.full_type,inventory.modules[i])&&eq(p.endpoints,r.accepted[i].endpoints));
  check("direct_imports:"+i,eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),p.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const dep of p.imports){direct++;check("full_pair:"+i+":"+dep,eq(p.direct_dependency_pins[dep],available[dep]));}
  check("standard_axioms:"+i,eq(Object.keys(p.accepted_record.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(p.accepted_record.observed_axioms).every(a=>a.length===new Set(a).size&&a.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
  check("standalone_authority:"+i,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null);
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+H(py(p.accepted_record)).bytes;
  check("three_stages:"+i,p.saved_stage_records.length===3);
  for(const [j,s] of p.saved_stage_records.entries()){
   const name=String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j],old=r.stages.find(x=>x.name===name),body=Object.fromEntries(Object.entries(old).filter(([k])=>k!=="name")),rec=p.accepted_record.stage_receipts[j],pin=H(py(s));known+=pin.bytes;receipts.push(rec);
   check("complete_stage:"+name,eq(s,body)&&s.status==="PASS"&&s.returncode===0&&s.warning_seen===false&&s.failure===null);
   check("receipt:"+name,rec.name===name&&rec.status==="PASS"&&rec.sha256===pin.sha256&&eq(pin,pin3(srb.serialized_record_pins[3*i+j])));
   check("object_only_bindings:"+name,eq(s.direct_dependency_bindings,Object.fromEntries(p.imports.map(m=>[m,available[m].object]))));
  }available[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 check("five_direct_pairs",direct===5);check("six_receipts",eq(receipts,srb.accepted_receipts)&&eq(srb.bindings,r.stage_record_bindings));
 check("exact_caps",known===5190602&&c.limits.max_selected_total_bytes===known+3*1048576&&c.limits.max_object_bytes===3706864&&c.limits.max_total_uncompressed_bytes===134217728);
 check("one_current_archive",rx.includes("ORIGINAL_IDS = ((52415921890, 18101220754),)")&&rx.includes('STATE["original_download_requests"] <= 1'));
 check("persist_before_transfer",rx.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<rx.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'));
 check("metadata_before_transfer",rx.indexOf("verify_original_metadata(case, work)")<rx.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'));
 check("additive_only",rx.includes('method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")')&&!rx.includes('"git/refs')&&!rx.includes("subprocess.Popen"));
 check("six_activation_fields",rx.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 check("distinct_non_author_controls",rx.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&rx.includes('require(len(reviewers) == 2'));
 check("regular_only_extraction",rx.includes("item.isfile() and not item.issparse() and not item.linkname")&&rx.includes('require(len(regular) == 1')&&rx.includes('require(set(members) == set(wanted)'));
 check("dynamic_receipts",(rx.match(/"original_stage_receipts": 3 \* len\(verified\)/g)||[]).length===2&&rx.includes('"original_stage_receipts": 6'));
 check("data_only_workflow",wf.includes("python3 -m py_compile")&&wf.includes("receive_originals.py receive")&&!wf.includes("lake ")&&!wf.includes("lean ")&&wf.includes("persist-credentials: false"));
 return{schema:"root95-next2-receiver-current-checks-v1",checks_passed:rows.filter(x=>x.ok).length,checks_failed:rows.filter(x=>!x.ok).length,checks:rows,actions:{native:0,original:0,parser:0,archive:0,opaque:0,ref:0}};
}
if(typeof module!=="undefined")module.exports={verifyNextTwoReceiverControl};
