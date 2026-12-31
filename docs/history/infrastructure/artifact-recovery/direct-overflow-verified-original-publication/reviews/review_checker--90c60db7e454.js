return function review(I,H){
 const checks=[];const ck=(name,ok,details)=>checks.push({name,ok:!!ok,...(details===undefined?{}:{details})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const block=(s,name)=>{const rows=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];const n=rows.findIndex(x=>x[1]===name);if(n<0)throw Error("Missing "+name);let end=n+1<rows.length?rows[n+1].index:s.indexOf('if __name__==',rows[n].index);if(end<0)end=s.length;return s.slice(rows[n].index,end);};
 for(const [n,x]of Object.entries(I.files))ck("whole_"+n,same(H.pin(x.body),x.pin));
 const c=I.files.Controller.body,w=I.files.Workflow.body,p=JSON.parse(I.files.Plan.body),a=JSON.parse(I.files.ActivationTemplate.body),s=JSON.parse(I.files.StageContract.body),d=JSON.parse(I.files.Delta.body);
 const old=I.oldController.body,op=JSON.parse(I.oldPlan.body);
 for(const [n,pin]of Object.entries(d.literal_reused_functions)){
  const ob=block(old,n),nb=block(c,n);ck("literal_helper_"+n,ob===nb);ck("helper_pin_"+n,same(H.pin(nb),pin));
 }
 ck("literal_16_helpers",Object.keys(d.literal_reused_functions).length===16);
 ck("original_metadata_literal",same(p.original,op.original));
 ck("same14selections",same(p.selections,op.selections)&&p.selections.length===14);
 ck("same4stage_logs",same(p.stages,op.stages)&&p.stages.length===4);
 const wp={repository:"taco-jpg/p196-algorithm",method:"POST",endpoint:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs",encoding:"base64",maximum_original_roles:14,maximum_post_attempts_including_manifest:15,deduplicate_identical_raw_bytes:true,manifest_last:true,all_original_members_verified_before_first_post:true,whole_git_blob_readback_after_each_post:true,automatic_retry:false,unknown_outcome:"STOP_NO_RETRY_PRESERVE_ATTEMPT",other_git_writes:0};
 ck("explicit_bounded_write_policy",same(p.write_policy,wp));
 ck("workflow_explicit_write_read",w.includes("permissions:\n  contents: write\n  actions: read\n"));
 ck("new_scope",p.control.prefix==="research/checkpoints/root972-hosted646137-evidence-publish1"&&p.control.only_added_activation===p.control.prefix+"/ACTIVATE.json");
 ck("wrapper_exact_original_failure",same(p.wrapper,{run:52978967837,job:164033139345,head:"45d59619bcc9b4361727e04d38a5d0fb1d481d6b",run_attempt:1,conclusion:"failure",artifact:18335453247,archive_bytes:4359724,archive_sha256:"b6d167d6243734285ed4c89c45d72fa3dfd829e081efd12f74125df45fb795d2",expected_file_count:44}));
 ck("wrapper_identity_recorded_in_root",I.rootOutcome.includes(p.wrapper.archive_sha256)&&I.rootOutcome.includes(String(p.wrapper.artifact)));
 ck("plan_pin_embedded",c.includes('PLAN_PIN='+JSON.stringify(I.files.Plan.pin)));
 ck("new_bootstrap_pin",w.includes(JSON.stringify(I.files.Controller.pin)));
 for(const r of s.required_stage_files){
  const key=r.path.endsWith("PUBLISH.py")?"Controller":r.path.endsWith("PLAN.json")?"Plan":"Workflow";
  ck("stage_pin_"+key,r.git_blob===I.files[key].pin.git_blob&&r.sha256===I.files[key].pin.sha256&&r.bytes===I.files[key].pin.bytes);
 }
 ck("disabled_parent_and_peer",a.expected_parent===null&&a.independent_peer===null);
 ck("author_status_not_activated",a.status!=="ROOT_AUTHORIZED_FIXED_646137_EVIDENCE_BLOB_WRITES");
 const g=block(c,"guard"),v=block(c,"verified_wrapper"),post=block(c,"publish_one"),main=block(c,"main"),emit=block(c,"emit");
 const requiredGuard=[
  'os.environ.get("GITHUB_REPOSITORY")==REPO',
  'os.environ.get("GITHUB_EVENT_NAME")=="push"',
  'os.environ.get("GITHUB_REF")=="refs/heads/main"',
  'os.environ.get("GITHUB_RUN_ATTEMPT")=="1"',
  'os.environ.get("GITHUB_RUN_NUMBER")=="1"',
  'source["git_blob"]==sys.argv[1]',
  'plan["write_policy"]==WRITE_POLICY',
  'plan["permissions"]=={"contents":"write","actions":"read"}',
  'control==expected',
  'event["before"]==parent and event["after"]==trigger',
  '[p["sha"] for p in head["parents"]]==[parent]',
  'len(diff["files"])==1',
  'diff["files"][0]["filename"]==CONTROL',
  'diff["files"][0]["status"]=="added"',
  'peer["status"]=="PASS_HOSTED646137_BOUNDED_BLOB_PUBLICATION_REVIEW"',
  'peer["failed"]==0',
  'peer["write_policy"]==WRITE_POLICY',
  'run["status"]=="completed" and run["conclusion"]=="failure"',
  'job["status"]=="completed" and job["conclusion"]=="failure"',
  'artifact["digest"]=="sha256:"+DIGEST'
 ];
 requiredGuard.forEach(x=>ck("guard_"+x,g.includes(x)));
 const requiredWrapper=[
  'validate_members(items)','sum(not x.is_dir() for x in items)==44',
  'member("archive/HOSTED646137_VERIFIED_ORIGINAL.zip")',
  '"sha256":original["archive_sha256"]',
  'validate_members(original_items)','choose_and_bind(original_reader,original_items,plan)',
  'manifest["archive"]==archive_pin','manifest["members"]==original_inventory',
  'manifest["links"]==links','summary["selected_files"]==14',
  'failure["git_writes"]==0','failure["download"]["artifact_api_requests"]==1',
  '[r["role"] for r in manifest["selected"]]==[r[0] for r in SELECTORS]',
  'saved_raw==chosen["raw"]','sum(x["original"]["bytes"] for x in copies)<=33554432'
 ];
 requiredWrapper.forEach(x=>ck("wrapper_"+x,v.includes(x)));
 const requiredPost=[
  'need(PREWRITE_AUTHORIZED,',
  'index==len(POST_ATTEMPTS) and 0<=index<len(PUBLICATION_QUEUE)<=15',
  'pin(raw)==expected and len(raw)<=16777216',
  'POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"',
  'base64.b64encode(raw).decode("ascii")',
  'len(wire)<=22369752',
  'save_local("publication/"+str(index).zfill(2)+".started.json",serial(attempt))',
  'POST_ATTEMPTS.append(attempt)',
  'method="POST"',
  'urllib.request.build_opener(NoRedirect).open(req,timeout=180)',
  'status==201 and len(response_raw)<=65536',
  'value["sha"]==expected["git_blob"]',
  'remote_raw=read_blob(expected)',
  'remote_raw==raw',
  'PUBLISHED.append(verified)'
 ];
 requiredPost.forEach(x=>ck("post_"+x,post.includes(x)));
 ck("record_before_transmit",post.indexOf('save_local("publication/')<post.indexOf('urllib.request.Request(POST_URL')&&post.indexOf('POST_ATTEMPTS.append')<post.indexOf('urllib.request.Request(POST_URL'));
 ck("single_POST_site",(c.match(/method="POST"/g)||[]).length===1);
 ck("no_other_remote_mutation",!/\bmethod=["'](?:PATCH|PUT|DELETE)["']/.test(c));
 ck("no_archived_execution",!/(?:subprocess|Popen|os\.system|exec\(|eval\(|runpy|importlib)/.test(c));
 ck("only_wrapper_download",main.includes("wrapper_raw=download()")&&(main.match(/download\(\)/g)||[]).length===1);
 ck("verification_before_prewrite",main.indexOf("verified_wrapper(wrapper_raw,plan)")<main.indexOf("PREWRITE_AUTHORIZED=True"));
 ck("queue_before_prewrite",main.indexOf("PUBLICATION_QUEUE=queue")<main.indexOf("PREWRITE_AUTHORIZED=True"));
 ck("prewrite_before_any_POST",main.indexOf("PREWRITE_AUTHORIZED=True")<main.indexOf("publish_one(index)"));
 ck("identical_alias_byte_check",main.includes('prior["original"]==row["original"] and prior["raw"]==raw'));
 ck("manifest_last",main.includes('queue.append({"roles":["manifest"]')&&main.includes('PUBLISHED[-1]["roles"]==["manifest"]'));
 ck("queue_bound_and_identity",main.includes('len(queue)<=15 and all(pin(x["raw"])==x["original"] for x in queue)'));
 ck("prewrite_record",main.includes('save_local("PREWRITE_VERIFIED.json",serial(prewrite))'));
 ck("no_native_promotion",main.includes('"native_calls":0,"test_calls":0')&&main.includes('"other_git_writes":0'));
 ck("uncertain_no_retry",c.includes('"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"'));
 ck("zero_attempt_label",c.includes('"NOT_STARTED" if not POST_ATTEMPTS'));
 ck("output_bounds",emit.includes("size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES"));
 ck("write_payload_bound",4*Math.ceil(16777216/3)+34<=22369752);
 ck("whole_blob_readback_bound",Math.ceil(4*16777216/3)*1.02+1000<2*16777216+4096);
 ck("old_workflow_read_only",I.oldWorkflow.body.includes("permissions:\n  contents: read\n  actions: read\n"));
 ck("no_source_entry_change",p.io_policy.compiler_calls===0&&p.io_policy.provider_calls===0&&p.io_policy.target_calls===0&&p.io_policy.original_artifact_download_requests===0&&p.io_policy.job_log_requests===0);
 return {schema:"P196_ROOT972_BOUNDED646_PUBLISHER_DISTINCT_CHECKS_V1",checks,check_count:checks.length,failed:checks.filter(x=>!x.ok).length,python_calls:0,archive_calls:0,proposed_POST_calls:0,native_calls:0,qualification:"Independent V8 source/control comparisons. Runtime archive validation and bounded writes remain unexecuted."};
};