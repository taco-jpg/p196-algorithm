function checkCollector(files,original102,config,hashText){
 const checks=[];function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function canon(x){return Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;}
 const get=p=>files[p].text,js=p=>JSON.parse(get(p));
 for(const [p,f]of Object.entries(files))ck("full_payload_pin:"+p,eq(hashText(f.text),f.pin),f.pin);
 const s=get("source/publish_original_artifacts.py"),w=get("source/workflow.yml"),bs=get("baseline/publish_original_artifacts.py"),bw=get("baseline/workflow.yml");
 const inv=js("EXACT_INVERSES.json"),api=js("SOURCE_API.json"),fixed=js("FIXED_ORIGINAL_BINDINGS.json"),meta=js("DEPLOYED_METADATA_BINDINGS.json"),contract=js("CUSTODY_CONTRACT.json"),plan=js("original/EXPECTED_SOURCE_PLAN.json"),dep=js("original/COMPLETE_ORIGINAL100.json"),peer=js("original/GENUINE_SOURCE_PEER.json"),prep=js("original/PREPARATION_SOURCE_PACKET.json"),prepRoot=js("original/PREPARATION_ROOT_REVIEW.json");
 const derived=eval("("+get("DERIVE_CONTROLS.js")+")")(bs,bw,config,hashText);
 ck("deterministic_source",derived.source===s);ck("deterministic_workflow",derived.workflow===w);ck("deterministic_inverse",eq(derived.inverse,inv));
 for(const [kind,oldText,newText,n]of [["source",bs,s,8],["workflow",bw,w,6]]){
  const family=inv[kind];ck(kind+":group_count",family.groups.length===n&&family.group_count===n);
  ck(kind+":old_pin",eq(hashText(oldText),family.original));ck(kind+":new_pin",eq(hashText(newText),family.revised));
  let f=oldText;
  for(const g of family.groups){
   ck(kind+":"+g.id+":before",eq(hashText(f),g.before));ck(kind+":"+g.id+":count",f.split(g.from).length-1===g.count);
   const positions=[];for(let i=f.indexOf(g.from);i>=0;i=f.indexOf(g.from,i+g.from.length))positions.push(i);
   ck(kind+":"+g.id+":positions",eq(positions,g.positions));
   ck(kind+":"+g.id+":revised_positions",eq(positions.map((p,i)=>p+i*(g.to.length-g.from.length)),g.revised_positions));
   f=f.split(g.from).join(g.to);ck(kind+":"+g.id+":after",eq(hashText(f),g.after));
  }
  ck(kind+":whole_forward",f===newText);
  let r=newText;
  for(const g of [...family.groups].reverse())for(const at of [...g.revised_positions].reverse()){
   ck(kind+":"+g.id+":inverse_slice:"+at,r.slice(at,at+g.to.length)===g.to);
   r=r.slice(0,at)+g.from+r.slice(at+g.to.length);
  }
  ck(kind+":whole_reverse",r===oldText);
 }
 ck("zero_algorithm_or_resource_change",inv.algorithm_changes===0&&inv.limit_changes===0&&api.algorithm_changes===0&&api.resource_changes===0);
 ck("exact_generic_declaration_count",api.generic_declarations.length===8);
 for(const g of api.generic_declarations){const a=bs.slice(g.old_span.start_utf16,g.old_span.end_utf16),b=s.slice(g.new_span.start_utf16,g.new_span.end_utf16);ck("generic:"+g.name+":exact",a===b&&b===g.text);ck("generic:"+g.name+":pin",eq(hashText(b),g.pin));}
 let mn=api.main.text;
 const oldMain=bs.slice(api.main.old_span.start_utf16,api.main.old_span.end_utf16);
 ck("main:full_current",mn===s.slice(api.main.new_span.start_utf16,api.main.new_span.end_utf16));
 for(const[from,to]of [[config.token,"e8-phase-eleven-carry-sixth-source04-first-source-collector"],[config.producer_branch,"research/e8-phase-eleven-carry-sixth-source-prepare04"],[config.producer_workflow,".github/workflows/research-e8-phase-eleven-carry-sixth-source-prepare04.yml"]]){ck("main:single_identity:"+from,mn.split(from).length-1===1);mn=mn.replace(from,to);}
 ck("main:only_three_literal_changes",mn===oldMain);
 for(const lit of [
 'REPO = "taco-jpg/p196-algorithm"',
 'BRANCH = "'+config.branch+'"','WORKFLOW = "'+config.workflow+'"',
 'ORIGINAL_RUN = 52032784452','ORIGINAL_JOB = 160883014226','ORIGINAL_HEAD = "1ea0899ffa720ddca629568b3cbd4427533a28d5"',
 'PREFIX = "'+config.output_prefix+'"',
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
 'signal.setitimer(signal.ITIMER_REAL, 1200)','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert not out.exists()',
 'assert original["status"] == "completed" and original["conclusion"] == "success"',
 'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
 'assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
 'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert path in ("/git/blobs", "/git/trees")',
 'status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"',
 'assert len(data) == size and sha(data) == digest'
 ])ck("source_literal:"+lit,s.includes(lit));
 for(const lit of[
 'timeout-minutes: 30','timeout-minutes: 22','timeout-minutes: 3',
 'timeout --signal=TERM --kill-after=30s 1260s python3','PYTHONOPTIMIZE: \'0\'','LEAN_NUM_THREADS: \'1\'',
 'persist-credentials: false','fetch-depth: 1','sparse-checkout-cone-mode: false',
 'if: always()','assert p.stat().st_size == '+hashText(s).bytes,hashText(s).sha256,
 "assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0",
 "assert r['output_tree']==r['current_tree']"
 ])ck("workflow_literal:"+lit,w.includes(lit));
 const sparse=w.split("sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode")[0].trim().split("\n").map(x=>x.trim());
 ck("one_exact_checkout_leaf",eq(sparse,["/"+config.control_directory+"/publish_original_artifacts.py"]));
 ck("no_added_exceptions",api.new_exceptions.length===0&&!api.archive_caps.packed_native_result_exception&&!api.archive_caps.large_inventory_exception);
 ck("no_original_job_log_call",!s.includes("/logs"));ck("no_runtime_proof_or_intake_commands",!/\b(subprocess|os\.system|lake|lean)\b/.test(s));
 ck("raw_parts_before_zip_parse",s.indexOf("for i, offset in enumerate(range(0, len(data), PART))")<s.indexOf("with zipfile.ZipFile(io.BytesIO(data))"));
 ck("final_flush_before_success",s.indexOf("        flush()\n        STATE.update(status=")>0);
 ck("preservation_does_not_claim_unconditional_early_flush",api.preservation_contract.tree_flush.includes("No unconditional pre-parse"));
 const raw=get("original/PRESERVED_PRODUCER_LOG.txt"),rawApi=js("original/PRESERVED_PRODUCER_LOG_API.json");
 ck("saved_API_contains_exact_raw",rawApi.structuredContent.content===raw);
 ck("producer_log_already_consumed",fixed.producer_original_log.state==="PERMANENTLY_CONSUMED_BY_ROOT");
 for(const e of fixed.saved_upload_log_excerpt)ck("saved_upload_excerpt:"+e.line,raw.split(/\r?\n/)[e.line-1]===e.text);
 ck("two_selected_originals",fixed.selected_originals.length===2);
 for(const a of fixed.selected_originals){
  ck("artifact:"+a.id+":exact_executable_tuple",s.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));
  ck("artifact:"+a.id+":log_ID_name",raw.includes("Artifact "+a.name+" has been successfully uploaded! Final size is "+a.bytes+" bytes. Artifact ID is "+a.id));
  ck("artifact:"+a.id+":log_SHA",raw.includes("SHA256 digest of uploaded artifact zip is "+a.sha256));
  ck("artifact:"+a.id+":untouched",a.state==="UNTOUCHED_ROOT_EXCLUSIVE_AT_AUTHORING");
 }
 ck("small_receipt_selected_first",Math.min(...fixed.selected_originals.map(x=>x.id))===17945631090&&s.includes("for aid in sorted(EXPECTED):"));
 ck("artifact_name_metadata_not_runtime_guard",api.request_contract.artifact_name_guard===false);
 for(const [k,v]of Object.entries(fixed.future))ck("future:"+k,k==="new_mathematical_acceptance"?v===0:v===null);
 ck("original_tuple_API_binding",eq(api.original_tuple,{run:52032784452,job:160883014226,head:"1ea0899ffa720ddca629568b3cbd4427533a28d5",attempt:1,branch:config.producer_branch,workflow:config.producer_workflow}));
 ck("parent_exact",fixed.parent.commit==="5c6b6014d3a6707b163da2097c229231b184dbbf"&&fixed.parent.tree==="d7678b8cb0402ffd684b55a14a1492204076b0e6");
 ck("parent_metadata_binding",meta.candidate_parent.sha===fixed.parent.commit&&meta.candidate_parent.tree.sha===fixed.parent.tree);
 ck("producer_metadata_binding",meta.producer.commit.sha===fixed.producer.head&&meta.producer.commit.tree.sha===fixed.producer.tree);
 ck("producer_root_review_pin",eq(hashText(get("original/PREPARATION_ROOT_REVIEW.json")),fixed.root_preparation_review));
 ck("baseline_source_deployed",meta.baseline.source_and_workflow_paths[0].git_blob===hashText(bs).git_blob);
 ck("baseline_workflow_deployed",meta.baseline.source_and_workflow_paths[1].git_blob===hashText(bw).git_blob);
 ck("baseline_packet_deployed",meta.baseline.source_and_workflow_paths[2].git_blob===hashText(get("baseline/SOURCE_PACKET.json")).git_blob);
 ck("baseline_exact_commit_tree",meta.baseline.commit.sha==="bd705601dd5f94552230d3723a3f70edc7046207"&&meta.baseline.commit.tree.sha==="5052ff94980d39aa61b52d64510538aa1d6cb9f0");
 const scope=fixed.source_scope,m=scope.source_files[0],lean=get("original/EightBulkLeftBoundaryCropClock.lean");
 ck("one_module_five_endpoints",scope.modules===1&&scope.endpoints===5&&scope.source_files.length===1&&m.endpoints.length===5);
 ck("full_Lean_identity",eq(hashText(lean),scope.source)&&scope.source.git_blob==="8debd2b8f83109305a069e59e754ce17d01eaf6a");
 ck("genuine_source_peer_pin",eq(hashText(get("original/GENUINE_SOURCE_PEER.json")),scope.genuine_source_peer));
 ck("genuine_source_peer_subject",eq(peer.source,scope.source)&&peer.check_count===1461&&peer.blockers.length===0);
 ck("source_peer_source_only",peer.status==="PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED");
 for(const ep of m.endpoints){const short=ep.split(".").at(-1);ck("endpoint:"+short,lean.includes("theorem "+short)&&lean.includes("#print axioms "+short));}
 ck("expected_plan_target",eq(plan.target_order,[m.module])&&Object.keys(plan.modules).length===1);
 ck("expected_plan_source",plan.modules[m.module].sha256===scope.source.sha256&&plan.modules[m.module].bytes===scope.source.bytes);
 ck("expected_plan_endpoints",eq(plan.modules[m.module].endpoints,m.endpoints));
 ck("expected_plan_counts",plan.target_counts.modules===1&&plan.target_counts.new_proof_modules===1&&plan.target_counts.printed_endpoints===5);
 ck("expected_plan_is_not_actual_output",fixed.reviewed_expected_plan.role==="Preparation expectation only, not observed original frozen output.");
 ck("full_expected_plan_pin",eq(hashText(get("original/EXPECTED_SOURCE_PLAN.json")),{git_blob:fixed.reviewed_expected_plan.git_blob,sha256:fixed.reviewed_expected_plan.sha256,bytes:fixed.reviewed_expected_plan.bytes}));
 ck("original622_plan_context",eq(plan.native_input,scope.original_input)&&scope.original_input.pairs===622);
 ck("full100_record_count",dep.count===100&&Object.keys(dep.records).length===100);
 for(const[n,r]of Object.entries(dep.records))ck("complete_original_record:"+n,eq(r,original102[n]),hashText(JSON.stringify(r)));
 const seen=new Set(),visit=n=>{if(seen.has(n))return;ck("closure_member:"+n,!!dep.records[n]);seen.add(n);for(const im of dep.records[n].imports||[])if(im.startsWith("P196."))visit(im);};
 for(const im of plan.modules[m.module].imports)visit(im);
 ck("exact_transitive_closure",eq([...seen].sort(),Object.keys(dep.records).sort()));
 ck("exact_per_target_names",eq(dep.per_target[m.module].names,[...seen].sort()));
 const topo=dep.per_target[m.module].topological_order;
 ck("topological_complete",topo.length===100&&eq([...topo].sort(),[...seen].sort()));
 for(let i=0;i<topo.length;i++)ck("topological_predecessors:"+topo[i],(dep.records[topo[i]].imports||[]).filter(x=>x.startsWith("P196.")).every(x=>topo.indexOf(x)>=0&&topo.indexOf(x)<i));
 for(const a of js("PARENT_ABSENCE.json").paths)ck("fresh_parent_path:"+a.path,a.absent===true);
 ck("root_owned_execution",contract.activation_owner==="root"||JSON.stringify(contract).includes("root"));
 ck("all_author_prohibited_actions_zero",Object.values(fixed.actions).every(x=>x===0));
 return {schema:"e8-cropclock-repair02-first-source-collector-author-checks-v1",status:"PASS_SOURCE_CONTROL_ONLY_UNACTIVATED",checks,check_count:checks.length,source:hashText(s),workflow:hashText(w),input_records:100,source_groups:8,workflow_groups:6,original_acquisition:0,compiler_calls:0,runtime_calls:0,ref_writes:0};
}
