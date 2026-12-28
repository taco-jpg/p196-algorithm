(function verifySixthIntakeCollectorPeer(I,G){
 const checks=[];const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const ck=(check,ok,detail)=>{checks.push({check,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(check);};
 const txt=role=>{const r=I.files.find(x=>x.role===role);if(!r)throw Error("missing input "+role);return I.texts[r.pin.git_blob];};
 const doc=role=>JSON.parse(txt(role));const pin=role=>G.textPin(txt(role));
 for(const r of I.files)ck("complete_input:"+r.role,eq(G.textPin(I.texts[r.pin.git_blob]),r.pin),r.pin);
 const old=txt("baseline_publisher"),src=txt("runtime_publisher"),ow=txt("baseline_workflow"),wf=txt("runtime_workflow");
 const d=doc("derivation"),api=doc("API"),c=doc("config"),p=doc("packet"),contract=doc("contract"),m=doc("author_manifest"),custody=doc("author_custody"),handoff=doc("author_handoff");
 const occurrences=(s,q)=>{const a=[];let at=0;while((at=s.indexOf(q,at))!==-1){a.push(at);at+=q.length;}return a;};
 const replaceAt=(s,positions,b,a)=>{for(const at of [...positions].reverse()){if(s.slice(at,at+b.length)!==b)throw Error("bad exact span "+at);s=s.slice(0,at)+a+s.slice(at+b.length);}return s;};
 const derivatives=[];
 function exact(label,before,after,groups,n){
  ck(label+":group_count",groups.length===n,n);let state=before;
  for(let j=0;j<groups.length;j++){
   const g=groups[j],q=label+":"+j+":"+g.label;
   ck(q+":full_before",eq(G.textPin(state),g.before_full),g.before_full);
   const actual=occurrences(state,g.before);
   ck(q+":nonempty_unique_regions",g.before.length>0&&g.after.length>0&&actual.length===g.count&&g.count>0,g.count);
   ck(q+":recorded_before",eq(actual,g.occurrences_before),actual);
   const expectedAfter=actual.map((at,i)=>at+i*(g.after.length-g.before.length));
   ck(q+":recorded_after",eq(expectedAfter,g.occurrences_after),expectedAfter);
   state=replaceAt(state,actual,g.before,g.after);
   ck(q+":full_after",eq(G.textPin(state),g.after_full),g.after_full);
   for(const [k,at]of g.occurrences_after.entries())ck(q+":exact_after_region:"+k,state.slice(at,at+g.after.length)===g.after,{at,length:g.after.length});
  }
  ck(label+":complete_forward",state===after,G.textPin(state));
  for(let j=groups.length-1;j>=0;j--){
   const g=groups[j],q=label+":reverse:"+j;
   ck(q+":full_after",eq(G.textPin(state),g.after_full),g.after_full);
   state=replaceAt(state,g.occurrences_after,g.after,g.before);
   ck(q+":full_before",eq(G.textPin(state),g.before_full),g.before_full);
  }
  ck(label+":complete_reverse",state===before,G.textPin(state));
  derivatives.push({label,groups:groups.length,regions:groups.reduce((a,g)=>a+g.count,0),before:G.textPin(before),after:G.textPin(after)});
 }
 exact("publisher",old,src,d.source_groups,24);exact("workflow",ow,wf,d.workflow_groups,6);
 ck("derivation_endpoints",eq(d.source_before,G.textPin(old))&&eq(d.source_after,G.textPin(src))&&eq(d.workflow_before,G.textPin(ow))&&eq(d.workflow_after,G.textPin(wf)),null);
 ck("derivation_disclaims_other_changes",d.all_other_text_unchanged===true&&d.resources_changed===false,null);
 function extract(s){
  const rows=s.split("\n"),starts=[];let off=0;for(const row of rows){starts.push(off);off+=row.length+1;}
  const out=[];
  for(let i=0;i<rows.length;i++){
   const match=/^( *)(def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*:\s*$/.exec(rows[i]);if(!match)continue;
   const depth=match[1].length;let end=i+1;
   while(end<rows.length&&(!rows[end].trim()||rows[end].search(/\S/)>depth))end++;
   const definition=rows.slice(i,end).join("\n").trimEnd(),header=rows[i];
   out.push({name:match[3],kind:match[2],indent:depth,header,header_pin:G.textPin(header),definition,definition_pin:G.textPin(definition),start_utf16:starts[i],end_utf16:starts[i]+definition.length});
  }return out;
 }
 const a=extract(old),b=extract(src);
 ck("independent_complete_API_before",eq(a,api.before_declarations),a.map(x=>x.name));
 ck("independent_complete_API_current",eq(b,api.current_declarations),b.map(x=>x.name));
 ck("fourteen_callables_one_class",b.filter(x=>x.kind==="def").length===14&&b.filter(x=>x.kind==="class").length===1,b.length);
 const changed=[];
 for(let j=0;j<b.length;j++){
  const x=b[j],y=a[j];ck("same_header:"+x.name,x.header===y.header,x.header);
  for(const [tag,row,s]of [["old",y,old],["current",x,src]]){
   ck(tag+":header_content:"+row.name,s.slice(row.start_utf16,row.start_utf16+row.header.length)===row.header,row.header_pin);
   ck(tag+":header_identity:"+row.name,eq(G.textPin(row.header),row.header_pin),row.header_pin);
   ck(tag+":whole_span:"+row.name,s.slice(row.start_utf16,row.end_utf16)===row.definition,{start:row.start_utf16,end:row.end_utf16});
   ck(tag+":whole_identity:"+row.name,eq(G.textPin(row.definition),row.definition_pin),row.definition_pin);
  }
  if(x.definition!==y.definition)changed.push(x.name);else ck("unchanged_entire_declaration:"+x.name,true,x.definition_pin);
 }
 ck("only_literal_two_changed_bodies",eq(changed,["inspect_packed_member","main"]),changed);
 ck("API_current_source",eq(api.source,G.textPin(src))&&eq(api.before_source,G.textPin(old)),null);
 const unchanged=b.filter((x,j)=>x.definition===a[j].definition).map(x=>({name:x.name,indent:x.indent,pin:x.definition_pin}));
 ck("API_complete_unchanged_list",eq(unchanged,api.unchanged_bodies),unchanged.map(x=>x.name));
 ck("API_changed_body_pins",eq(api.changed_bodies,b.filter(x=>changed.includes(x.name)).map(x=>({name:x.name,indent:x.indent,before:a.find(y=>y.name===x.name).definition_pin,after:x.definition_pin}))),null);
 const sourceConst=(name,s=src)=>{const r=new RegExp("^"+name+" = (.*)$","m").exec(s);if(!r)throw Error("constant "+name);return r[1];};
 for(const [name,value]of [["REPO","taco-jpg/p196-algorithm"],["BRANCH",c.branch],["WORKFLOW",c.workflow],["PREFIX",c.output_prefix],["ORIGINAL_HEAD",c.producer.head],["PACKER_SHA",c.producer.packer.sha256],["INTAKE_SHA",c.producer.controller.sha256],["INTAKE_PLAN_SHA",c.producer.result_plan.sha256]])ck("exact_literal:"+name,sourceConst(name)===JSON.stringify(value),value);
 for(const [name,value]of [["ORIGINAL_RUN",c.producer.run],["ORIGINAL_JOB",c.producer.job],["PACKED_ARTIFACT",c.originals[1].id]])ck("exact_numeric:"+name,sourceConst(name)===String(value),value);
 const block=src.slice(src.indexOf("EXPECTED = {"),src.indexOf("\n}",src.indexOf("EXPECTED = {"))+2);
 const expected=[...block.matchAll(/^\s+(\d+): \((\d+), "([0-9a-f]{64})", "([^"]+)"\),$/gm)].map(x=>({id:Number(x[1]),bytes:Number(x[2]),sha256:x[3],role:x[4]}));
 ck("only_two_exact_original_records",eq(expected,c.originals)&&expected.length===2,expected);
 const order=[...expected].sort((x,y)=>x.id-y.id).map(x=>x.id);
 ck("receipt_first_unchanged_sort",eq(order,[18025048962,18025342376])&&src.includes("for aid in sorted(EXPECTED):"),order);
 const terminal=doc("producer_terminal"),run=terminal.run,jobs=terminal.jobs.jobs,artifacts=terminal.artifacts.artifacts;
 ck("terminal_exact_run",run.id===c.producer.run&&run.head_sha===c.producer.head&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success",{id:run.id,head:run.head_sha,attempt:run.run_attempt,status:run.status,conclusion:run.conclusion});
 ck("terminal_exact_dispatch",run.head_branch==="research/e8-sixth-after-carry624-intake02"&&run.path===".github/workflows/research-e8-sixth-after-carry624-intake02.yml",run.path);
 ck("terminal_exact_job",jobs.length===1&&jobs[0].id===c.producer.job&&jobs[0].run_id===c.producer.run&&jobs[0].conclusion==="success",jobs.map(x=>({id:x.id,conclusion:x.conclusion})));
 ck("terminal_only_two_originals",artifacts.length===2,artifacts.map(x=>x.id));
 for(const r of expected){const at=artifacts.find(x=>x.id===r.id);ck("saved_artifact:"+r.id,!!at&&at.size_in_bytes===r.bytes&&at.digest==="sha256:"+r.sha256&&!at.expired&&at.workflow_run.id===c.producer.run&&at.workflow_run.head_sha===c.producer.head,r);}
 const intake=doc("producer_result_plan"),outer=txt("producer_outer"),packer=txt("producer_packer"),pw=txt("producer_workflow");
 ck("actual_current_controller_source",eq(pin("producer_controller"),c.producer.controller)&&intake.intake_sha256===c.producer.controller.sha256&&packer.includes('INTAKE_SHA = "'+c.producer.controller.sha256+'"'),c.producer.controller);
 ck("actual_output_plan",eq(pin("producer_result_plan"),c.producer.result_plan)&&intake.intake_path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",c.producer.result_plan);
 ck("actual_current_packer",eq(pin("producer_packer"),c.producer.packer)&&outer.includes('OUTPUT_TRANSPORT = "'+c.producer.packer.sha256+'"'),c.producer.packer);
 const oldC6b="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858";
 ck("parent_and_historical_result_stay_old_c6b",outer.includes('PARENT_INTAKE = "'+oldC6b+'"')&&outer.includes('\nRESULT_INTAKE = "'+oldC6b+'"'),oldC6b);
 ck("only_current_result_selects_reuse",outer.includes('CURRENT_RESULT_INTAKE = "'+c.producer.controller.sha256+'"')&&outer.includes('plan["intake_sha256"] == CURRENT_RESULT_INTAKE'),null);
 ck("625_only_accepted_Sixth_over624",intake.transport_artifact.baseline_pair_count===624&&intake.transport_artifact.accepted_pair_count===625&&eq(intake.transport_artifact.accepted_target_order,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&Object.keys(intake.transport_artifact.accepted_targets).length===1,null);
 ck("master_passed_correlates",intake.transport_artifact.master_status==="passed"&&src.includes('successor["original_master_status"] == "passed"')&&outer.includes('"parent_master_status": "passed"'),null);
 ck("upload_receipt_exact_field_produced",pw.includes("original_sixth_native_retried=False")&&src.includes('upload["original_sixth_native_retried"] is False'),null);
 ck("upload_receipt_exact_status_produced",pw.includes("status='ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS'")&&src.includes('upload["status"] == "ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"'),null);
 ck("upload_producer_archive_success_gate",pw.includes("complete=retained and all(d[k]=='success'")&&src.includes('("RECONSTRUCT_OUTCOME", "RESTORE_OUTCOME", "INTAKE_OUTCOME", "PACK_OUTCOME", "ARCHIVE_OUTCOME")'),null);
 for(const member of contract.selected_primary_members)ck("selected_member_generated_or_uploaded:"+member,pw.includes(member)||packer.includes(member.slice(member.lastIndexOf("/")+1))||outer.includes(member.slice(member.lastIndexOf("/")+1)),member);
 const sameGuards=[
 ['POST_only_immutable_objects','assert path in ("/git/blobs", "/git/trees")'],
 ['GET_no_body','assert method == "GET" and body is None'],
 ['GET_fixed_scope','assert path.startswith(("/actions/", "/git/commits/"))'],
 ['metadata_read_cap','data = r.read(8 * 1024**2 + 1)'],
 ['metadata_response_cap','assert len(data) <= 8 * 1024**2'],
 ['no_redirect_credentials','p.scheme == "https" and p.hostname and not p.username and not p.password'],
 ['download_bound','assert len(data) <= size'],
 ['download_full_hash','assert len(data) == size and sha(data) == digest'],
 ['no_optimization','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
 ['first_attempt_environment','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
 ['first_event','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
 ['one_prior_run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
 ['first_attempt_metadata','assert current["run_attempt"] == 1'],
 ['one_cpu','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
 ['core_zero','resource.setrlimit(resource.RLIMIT_CORE, (0, 0))'],
 ['address_space','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
 ['cpu_seconds','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
 ['wall_seconds','signal.setitimer(signal.ITIMER_REAL, 1200)'],
 ['member_count','assert 0 < len(infos) <= 10000'],
 ['expanded_cap','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
 ['no_duplicate_names','assert len(by_name) == len(infos)'],
 ['safe_zip_name','assert name not in names and "\\\\" not in name and "\\0" not in name'],
 ['no_path_escape','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
 ['canonical_relative_path','assert rel.parts and rel.as_posix() == name.rstrip("/")'],
 ['regular_modes_unencrypted','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],
 ['ordinary_member_bound','assert info.file_size <= MAX_MEMBER'],
 ['preserve_outer_before_decode','STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"'],
 ['inactive_journal_guard','assert aid == 17892508186 and aid == PACKED_ARTIFACT'],
 ['stream_only_exact_pack','assert aid == PACKED_ARTIFACT and info.filename == PACKED_MEMBER'],
 ['stream_pieces_bound','assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size'],
 ['stream_full_hash','assert offset == info.file_size and digest.hexdigest() == binding["sha256"]'],
 ['stream_eof','assert stream.read(1) == b""'],
 ['virtual_member_not_created','"original_member_git_blob_created": False'],
 ['no_inner_expansion','"inner_archive_expanded": False, "recompression": False'],
 ['full_failure_status','status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'],
 ['failure_receipt_saved','error_type=type(error).__name__, seconds=time.monotonic() - started)'],
 ['final_token_clear','finally:\n        TOKEN = None'],
 ['ordinary_skip_truthful','"individual_member_sha256_verified": False']
 ];
 for(const [name,s]of sameGuards)ck("unchanged_guard:"+name,old.includes(s)&&src.includes(s),s);
 for(const name of ["PART","MAX_EXPANDED","MAX_MEMBER","PACKED_MEMBER","PACK_RECEIPT_MEMBER","JOURNAL_MEMBER","BASE_ARCHIVE","BASE_MANIFEST_SHA"])ck("unchanged_global:"+name,sourceConst(name)===sourceConst(name,old),sourceConst(name));
 ck("journal_unreachable",!expected.some(x=>x.id===17892508186)&&expected[1].id!==17892508186,null);
 const archiveStart=src.indexOf("        for aid in sorted(EXPECTED):"),archiveEnd=src.indexOf("\n        flush()",archiveStart);
 const archive=src.slice(archiveStart,archiveEnd);
 ck("opaque_archive_flush_before_zip",archive.indexOf("            flush()")<archive.indexOf("with zipfile.ZipFile")&&archive.indexOf("OPAQUE_ORIGINAL_ARCHIVE_PRESERVED")<archive.indexOf("with zipfile.ZipFile"),null);
 ck("directory_flush_before_size_guards",archive.indexOf('STATE.setdefault("archive_directories"')<archive.indexOf("assert 0 < len(infos) <= 10000"),null);
 ck("all_regular_cap_before_unselected_skip",archive.indexOf("assert info.file_size <= MAX_MEMBER")<archive.indexOf("name not in SELECTED_PRIMARY_MEMBERS"),null);
 ck("pack_binding_before_stream",archive.indexOf("packed = inspect_packed_member")<archive.indexOf("add_large_packed_member(z, info, aid, packed)"),null);
 ck("selected_parse_modes_checked",src.includes("for info in (receipt_info, member):")&&src.includes("assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)"),null);
 ck("receipt_does_not_read_native_log",!src.includes("/logs")&&!wf.includes("/logs"),null);
 ck("no_subprocess_or_proof_or_intake_invocation",!/(?:subprocess|os\.system|lake |lean4checker|exec\(|eval\()/.test(src),null);
 ck("workflow_fixed_publisher_guard",wf.includes("p.stat().st_size == "+pin("runtime_publisher").bytes)&&wf.includes(pin("runtime_publisher").sha256)&&wf.includes("p.is_file() and not p.is_symlink()"),null);
 ck("single_runtime_sparse_path",eq(wf.split("sparse-checkout: |")[1].split("sparse-checkout-cone-mode:")[0].split("\n").map(s=>s.trim()).filter(Boolean),["/"+c.control_prefix+"/publish_original_artifacts.py"]),null);
 for(const s of ["timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s python3","persist-credentials: false","fetch-depth: 1","cancel-in-progress: false","retention-days: 90","if-no-files-found: error","PYTHONOPTIMIZE: '0'","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])ck("workflow_inherited_guard:"+s,wf.includes(s)&&ow.includes(s),null);
 ck("workflow_requires_own_receipt",wf.includes('test "$PUBLISH_OUTCOME" = success')&&wf.includes('test "$RECEIPT_OUTCOME" = success'),null);
 ck("workflow_requires_zero_mutation_and_execution",wf.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"),null);
 ck("no_semantic_credit",src.includes('"distinct_Sixth_on_Carry625_semantic_admission_performed": False')&&wf.includes("r['distinct_Sixth_on_Carry625_semantic_admission_performed'] is False")&&handoff.actual625===null&&contract.actual625===null&&custody.actual625===null,null);
 ck("current_packet_bindings",eq(p.publisher,pin("runtime_publisher"))&&eq(p.workflow_pin,pin("runtime_workflow"))&&eq(p.derivation,pin("derivation"))&&eq(p.API,pin("API")),null);
 ck("handoff_current_bindings",eq(handoff.packet,pin("packet"))&&eq(handoff.derivation,pin("derivation"))&&eq(handoff.manifest,pin("author_manifest"))&&eq(handoff.custody,pin("author_custody")),null);
 ck("manifest_count_bytes",m.payloads.length===29&&m.primary_payload_count===29&&m.payloads.reduce((s,r)=>s+r.pin.bytes,0)===1122434&&m.primary_payload_bytes===1122434,null);
 ck("manifest_paths_unique",new Set(m.payloads.map(r=>r.path)).size===m.payloads.length,null);
 for(const r of m.payloads)ck("manifest_full_payload:"+r.role,eq(G.textPin(I.texts[r.pin.git_blob]),r.pin),r.pin);
 ck("custody_full_bindings",eq(custody.manifest,pin("author_manifest"))&&custody.primary_payload_count===29&&custody.primary_payload_bytes===1122434&&eq(custody.candidate,handoff.candidate),null);
 const base=doc("baseline_acceptance").collector;
 ck("actually_successful_baseline",base.head===c.baseline.candidate&&base.tree===c.baseline.tree&&base.run===52151204179&&base.job===161262305801&&base.attempt===1&&base.conclusion==="success",base);
 ck("historical_inverse_not_selected",p.derivation.git_blob==="894185041e15370032e1139489a43644d6e358ca"&&handoff.exact_inverse_qualification.includes("superseded586c"),null);
 return {schema:"p196.e8.sixth-intake02.first-original-collector.independent-control-checks.v1",status:"PASS_SOURCE_CONTROL_METADATA_ONLY",check_count:checks.length,checks,derivatives,callable_headers:14,unchanged_callable_bodies:12,changed_callable_bodies:changed,resources_changed:false,originals_requested:0,runtime_actions:0,actual625:null};
})
