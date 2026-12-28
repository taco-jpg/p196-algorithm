function verify(input,H,G){
 const checks=[];function ck(check,ok,detail){checks.push({check,result:ok?"PASS":"FAIL",detail});}
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const t=k=>input.files[k].text,j=k=>JSON.parse(t(k));
 for(const[k,v]of Object.entries(input.files)){const p=G.textPin(v.text);ck("full_git_blob:"+k,p.git_blob===v.pin.git_blob,p.git_blob);ck("full_sha256:"+k,p.sha256===v.pin.sha256,p.sha256);ck("full_utf8_size:"+k,p.bytes===v.pin.bytes,p.bytes);}
 const p=j("packet"),h=j("handoff"),api=j("API"),inv=j("inverse"),contract=j("contract"),bindings=j("bindings"),plan=j("result_plan"),outer=j("producer_outer"),accept=j("accepted_left"),terminal=j("producer_terminal"),manifest=j("manifest"),custody=j("custody");
 const current=t("current_publisher"),wf=t("current_workflow"),baseline=t("baseline_publisher"),bwf=t("baseline_workflow"),pwf=t("producer_workflow");
 ck("exact_subject_candidate",h.subject.candidate==="e80baeeed3d9896cb1788ca84fe8201d2a34a8e9"&&h.subject.tree==="d8401ea6c0c51b0324bd60ec1db0458a83c88cfe",h.subject);
 ck("fixed_parent_root151",h.subject.parent==="e46bcbb9418d402b3a57fd15c2abf9d7b1104299"&&h.subject.parent_tree==="2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601",p.parent);
 ck("packet_current_bindings",same(p.current_publisher,G.textPin(current))&&same(p.current_workflow,G.textPin(wf)),null);
 for(const kind of["publisher","workflow"]){const d=inv[kind],old=kind==="publisher"?baseline:bwf,cur=kind==="publisher"?current:wf;
 ck(kind+":complete_inverse_old",d.baseline_full===old&&same(d.baseline_pin,G.textPin(old)),null);
 ck(kind+":complete_inverse_current",d.current_full===cur&&same(d.current_pin,G.textPin(cur)),null);
 ck(kind+":group_count",d.groups.length===(kind==="publisher"?11:4),d.groups.length);
 let s=old,total=0;
 for(const g of d.groups){const count=s.split(g.from).length-1;ck(kind+":replacement_count:"+g.name,count===g.count&&count>0,{count,declared:g.count});ck(kind+":unambiguous:"+g.name,!s.includes(g.to),null);s=s.split(g.from).join(g.to);total+=count;}
 ck(kind+":all_forward_bytes",s===cur,null);ck(kind+":region_count",total===(kind==="publisher"?28:15),total);
 for(const g of [...d.groups].reverse()){const count=s.split(g.to).length-1;ck(kind+":reverse_count:"+g.name,count===g.count,count);s=s.split(g.to).join(g.from);}
 ck(kind+":all_reverse_bytes",s===old,null);
 }
 ck("only_identity_algorithm_delta",inv.algorithm_changes===0&&inv.resource_changes===0,null);
 const lines=s=>s.split("\n");
 function spans(s){const ls=lines(s),out=[];let offset=0;const offsets=[];for(const l of ls){offsets.push(offset);offset+=l.length+1;}
 for(let i=0;i<ls.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)/.exec(ls[i]);if(!m)continue;const indent=m[1].length;let end=i+1;
 while(end<ls.length){const l=ls[end],trim=l.trimStart();if(l.trim()&&!trim.startsWith("#")&&l.length-trim.length<=indent)break;end++;}
 const full=ls.slice(i,end).join("\n")+(end<ls.length?"\n":"");out.push({name:m[3],kind:m[2],indent,header:ls[i],full});}return out;}
 const a=spans(current),b=spans(baseline);ck("complete_function_class_population",a.length===15&&b.length===15&&api.declarations.length===15,a.map(x=>x.name));
 const changed=[];
 for(let i=0;i<a.length;i++){const c=a[i],o=b[i],d=api.declarations[i];ck("own_header:"+c.name,c.header===o.header,c.header);ck("API_span:"+c.name,d.name===c.name&&d.current_full===c.full&&d.baseline_full===o.full&&same(d.current_pin,G.textPin(c.full))&&same(d.baseline_pin,G.textPin(o.full)),null);
 ck("span_classification:"+c.name,d.byte_identical===(c.full===o.full),d.byte_identical);
 let normalized=c.full;for(const g of [...inv.publisher.groups].reverse())normalized=normalized.split(g.to).join(g.from);ck("function_inverse:"+c.name,normalized===o.full,null);
 if(c.full!==o.full)changed.push(c.name);
 if(c.indent>0)ck("nested_byte_identity:"+c.name,c.full===o.full,null);}
 ck("three_changed_declarations",same(changed,["request","inspect_packed_member","main"]),changed);
 ck("five_nested_unchanged",a.filter(x=>x.indent>0).length===5,null);
 ck("request_agent_only",a.find(x=>x.name==="request").full.replace("e8-exact-left-artifact-publication","e8-exact-foundation-artifact-publication")===b.find(x=>x.name==="request").full,null);
 ck("inspect_lane_prose_only",a.find(x=>x.name==="inspect_packed_member").full.replaceAll("Left","Foundation")===b.find(x=>x.name==="inspect_packed_member").full,null);
 const stripHeader=s=>s.slice(s.indexOf("            data = download(aid)"),s.indexOf("\n        flush()\n        STATE.update(status="));
 let archive=stripHeader(current);for(const g of [...inv.publisher.groups].reverse())archive=archive.split(g.to).join(g.from);
 ck("whole_archive_body_identity_normalized",archive===stripHeader(baseline)&&archive.length>7000,{bytes:G.textPin(archive).bytes});
 ck("explicit_receipt_first_once",(current.match(/for aid in \(/g)||[]).length===1&&current.includes("for aid in (18012554667, 18014335175):"),contract.acquisition_order);
 ck("order_contract",same(contract.acquisition_order,[18012554667,18014335175])&&same(h.original_acquisition_order,contract.acquisition_order)&&same(p.download_order,contract.acquisition_order),null);
 ck("no_numeric_order_substitute",!current.includes("for aid in sorted("),null);
 for(const e of contract.originals){const m=bindings.producer.fresh_artifacts.artifacts.find(x=>x.id===e.id),q=terminal.artifacts.artifacts?.find(x=>x.id===e.id)||terminal.artifacts.find?.(x=>x.id===e.id);
 ck("artifact_tuple:"+e.id,current.includes(e.id+": ("+e.bytes+', "'+e.sha256+'", "'+e.role+'")'),e);
 ck("saved_artifact_metadata:"+e.id,!!m&&m.id===e.id&&m.name===e.name&&m.size_in_bytes===e.bytes&&m.digest==="sha256:"+e.sha256&&m.expired===false&&m.workflow_run.id===52199351870&&m.workflow_run.head_sha==="b00ffcc821875b00a5648088d06b40866bfb5f67",null);
 ck("saved_terminal_artifact:"+e.id,!!q&&q.id===e.id&&q.size_in_bytes===e.bytes&&q.digest==="sha256:"+e.sha256,null);
 ck("unrequested_root_reservation:"+e.id,e.state==="UNREQUESTED_ROOT_EXCLUSIVE",null);}
 for(const[k,v]of Object.entries(api.current_global_bindings)){const lit=typeof v==="string"?JSON.stringify(v):String(v);ck("actual_global:"+k,current.includes(k+" = "+lit),v);}
 for(const side of["baseline","producer"]){const d=bindings[side],r=d.fresh_run;ck("saved_execution:"+side,r.id===d.run&&r.head_sha===d.head&&r.head_commit.tree_id===d.tree&&r.status==="completed"&&r.conclusion==="success"&&r.run_attempt===1,{head:d.head,run:d.run,tree:d.tree});}
 ck("executed_foundation_baseline",bindings.baseline.run===52203652701&&j("baseline_genuine").subject.candidate===bindings.baseline.head&&j("baseline_genuine").status==="PASS_GENUINE_EXACT_LARGE_COLLECTOR_FIRST_ACTIVATION_APPROVED",null);
 ck("consumed_producer_log_bound",bindings.producer.ownlog_status==="CONSUMED_FOREVER"&&h.producer.ownlog==="CONSUMED_FOREVER_DO_NOT_REQUEST",null);
 ck("actual_producer_receipt_schema",pwf.includes("original_left_native_retried=False")&&pwf.includes("ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"),null);
 ck("actual_plan_digest",same(p.expected_result_plan,G.textPin(t("result_plan")))&&outer.result_intake.plan.sha256===G.textPin(t("result_plan")).sha256&&current.includes('INTAKE_PLAN_SHA = "'+G.textPin(t("result_plan")).sha256+'"'),null);
 ck("exact_intake_validator",plan.intake_sha256==="e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55"&&current.includes('INTAKE_SHA = "'+plan.intake_sha256+'"')&&current.includes('INTAKE_PATH = "'+plan.intake_path+'"'),null);
 const ta=plan.transport_artifact,mod="P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts",target=ta.accepted_targets[mod];
 ck("one_left_target_only",same(ta.accepted_target_order,[mod])&&Object.keys(ta.accepted_targets).length===1&&accept.module===mod&&accept.endpoints.length===5,null);
 ck("accepted_left_source_object",target.source_sha256===accept.source.sha256&&target.object_sha256===accept.object.sha256&&target.receipt_sha256===accept.target_receipt.sha256,target);
 ck("master_stays_failed",ta.master_status==="failed"&&ta.execution_sha256===accept.master.sha256&&outer.expected_result.parent_master_status==="failed",null);
 ck("crop623_to_left624",ta.baseline_pair_count===623&&ta.accepted_pair_count===624&&ta.baseline_modules_sha256==="958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",null);
 ck("seam_heads_excluded",same(outer.expected_result.excluded_target_order,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]),null);
 const required=[
 'assert path in ("/git/blobs", "/git/trees")','assert method == "GET" and body is None','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert original["status"] == "completed" and original["conclusion"] == "success"','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
 'assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','record = {"artifact_id": aid','"status": "DOWNLOAD_STARTED"','assert len(data) == size and sha(data) == digest',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','signal.setitimer(signal.ITIMER_REAL, 1200)','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','PART = 4 * 1024**2','r.read(8 * 1024**2 + 1)',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert info.file_size <= MAX_MEMBER','assert MAX_MEMBER < info.file_size <= MAX_EXPANDED',
 'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
 'assert receipt["producer_sha256"] == PACKER_SHA','assert accepted["source_plan_sha256"] == INTAKE_PLAN_SHA','assert source_plan["intake_sha256"] == INTAKE_SHA','assert successor["original_master_status"] == "failed"','assert upload["proof_actions"] == upload["runtime_downloads"] == 0','assert upload["original_left_native_retried"] is False',
 'assert offset == info.file_size and digest.hexdigest() == binding["sha256"]','"original_member_git_blob_created": False','"inner_archive_expanded": False','"recompression": False','"all_original_members_individually_published": False','"distinct_Left_on_Crop623_successor624_semantic_admission_performed": False','error_type=type(error).__name__'
 ];
 for(const s of required)ck("preserved_guard:"+s,current.includes(s),null);
 ck("receipt_saved_before_download_dispatch",current.indexOf('STATE["artifacts"].append(record); save()')<current.indexOf('url = request("/actions/artifacts/"'),null);
 ck("archive_flush_before_directory",current.indexOf('"OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<current.indexOf('with zipfile.ZipFile(io.BytesIO(data)) as z:'),null);
 ck("journal_exception_remains_unreachable",current.includes("assert aid == 17892508186 and aid == PACKED_ARTIFACT")&&current.includes("PACKED_ARTIFACT = 18014335175"),null);
 ck("no_loop_retry",!/\bretry\b/i.test(current.replaceAll("FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY",""))&&!/subprocess|os\.system|exec\(|eval\(/.test(current),null);
 ck("resources_unchanged_exact",same(api.resources,contract.resources)&&contract.resources.address_space_bytes===1073741824&&contract.resources.cpu_seconds===600&&contract.resources.regular_member_bytes===67108864&&contract.resources.total_expanded_bytes===536870912,null);
 ck("workflow_fixed_hash_size",wf.includes("p.stat().st_size == 34429")&&wf.includes(G.textPin(current).sha256),null);
 const sparse=/sparse-checkout: \|\n([\s\S]*?)\n\s*sparse-checkout-cone-mode: false/.exec(wf);
 const selectors=sparse?sparse[1].split("\n").map(x=>x.trim()).filter(Boolean):[];
 ck("single_runtime_checkout",same(selectors,p.runtime_checkout_paths.map(x=>"/"+x))&&selectors.length===1,selectors);
 ck("workflow_immutable_checkout",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&wf.includes("persist-credentials: false")&&wf.includes("fetch-depth: 1"),null);
 ck("workflow_retained_job_limits",wf.includes("timeout-minutes: 30")&&wf.includes("timeout --signal=TERM --kill-after=30s 1260s")&&wf.includes("cancel-in-progress: false"),null);
 ck("workflow_success_contract",wf.includes("r['output_tree']==r['current_tree']")&&wf.includes("r['all_original_archive_bytes_preserved'] is True")&&wf.includes("r['all_original_members_individually_published'] is False"),null);
 ck("candidate_payloads_count",p.members.length===20&&manifest.primary_count===24&&manifest.primary_bytes===832910,null);
 let total=0;for(const f of manifest.files){const v=input.by_sha[f.pin.git_blob];ck("full_author_payload:"+f.path,typeof v==="string"&&same(G.textPin(v),f.pin),f.pin);total+=f.pin.bytes;}
 ck("full_author_total",total===832910&&manifest.files.length===24,total);
 ck("full_custody_subject",custody.subject.candidate===h.subject.candidate&&custody.subject.tree===h.subject.tree&&custody.manifest.git_blob===h.manifest.git_blob,null);
 ck("actual_successor_unclaimed",Object.values(p.actual_successor).every(x=>x===null)&&h.actual_successor===null&&api.semantic_admission_performed===false,null);
 return{schema:"p196.e8.left-first-large-collector.genuine-independent-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS":"FAIL",check_count:checks.length,checks,failures:checks.filter(x=>x.result==="FAIL"),runtime_calls:0,original_requests:0,ref_writes:0};
}
