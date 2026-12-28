(function(I,G){
const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
const text={},pins={};
for(const [role,item] of Object.entries(I)){text[role]=item.text;pins[role]=G.textPin(item.text);for(const f of ["git_blob","sha256","bytes"])ck("identity."+role+"."+f,pins[role][f]===item.pin[f]);}
const api=JSON.parse(text.API),inverse=JSON.parse(text.inverse),edits=JSON.parse(text.editPlan),failure=JSON.parse(text.failureReceipt),guard=JSON.parse(text.originalGuard),boundary=JSON.parse(text.boundary),authorChecks=JSON.parse(text.authorChecks);
const oldNamespace="e8-fourteen-seventh-boundary-carry625-02-first-result-collector01",newNamespace="e8-fourteen-seventh-boundary-carry625-02-first-result-collector02",oldCI="e8_fourteen_seventh_boundary_carry625_02_first_result_collector01_v1",newCI="e8_fourteen_seventh_boundary_carry625_02_first_result_collector02_v1";
const normalize=s=>s.split(newNamespace).join(oldNamespace).split(newCI).join(oldCI);
const states={publisher:text.baselinePublisher,workflow:text.baselineWorkflow};
ck("delta.exact_counts",inverse.edits.length===12&&edits.length===8&&inverse.edits.filter(e=>e.target==="publisher").length===8&&inverse.edits.filter(e=>e.target==="workflow").length===4);
for(const [i,e] of inverse.edits.entries()){
 ck("forward."+i+".before",pinEq(G.textPin(states[e.target]),e.before));
 ck("forward."+i+".count",states[e.target].split(e.from).length-1===e.count);
 states[e.target]=states[e.target].split(e.from).join(e.to);
 ck("forward."+i+".after",pinEq(G.textPin(states[e.target]),e.after));
}
ck("forward.publisher_complete",states.publisher===text.publisher);
ck("forward.workflow_complete",states.workflow===text.workflow);
for(const [i,e] of inverse.edits.slice().reverse().entries()){
 ck("reverse."+i+".after",pinEq(G.textPin(states[e.target]),e.after));
 ck("reverse."+i+".count",states[e.target].split(e.to).length-1===e.count);
 states[e.target]=states[e.target].split(e.to).join(e.from);
 ck("reverse."+i+".before",pinEq(G.textPin(states[e.target]),e.before));
}
ck("reverse.publisher_complete",states.publisher===text.baselinePublisher);
ck("reverse.workflow_complete",states.workflow===text.baselineWorkflow);
function parse(s,g){
 const ls=s.split("\n"),offsets=[];let offset=0;for(const line of ls){offsets.push(offset);offset+=line.length+1;}
 const out=[];
 for(let i=0;i<ls.length;i++){
  const m=ls[i].match(/^( *)def ([A-Za-z_][A-Za-z_0-9]*)\(.*\):$/);if(!m)continue;
  const indent=m[1].length;let j=i+1;
  while(j<ls.length){if(ls[j].trim()!==""&&!ls[j].trimStart().startsWith("#")&&ls[j].match(/^ */)[0].length<=indent)break;j++;}
  const start=offsets[i],end=j<ls.length?offsets[j]:s.length,header=ls[i],definition=s.slice(start,end);
  out.push({name:m[2],indent,start_utf16:start,header_end_utf16:start+header.length,end_utf16:end,header,definition,header_pin:g.textPin(header),definition_pin:g.textPin(definition)});
 }
 return out;
}
const parsedOld=parse(text.baselinePublisher,G),parsedNew=parse(text.publisher,G);
ck("api.independent_declaration_count",parsedOld.length===11&&parsedNew.length===11);
ck("api.complete_old_record_equality",eq(parsedOld,api.baseline));
ck("api.complete_new_record_equality",eq(parsedNew,api.current));
for(const [version,source] of [["baseline",text.baselinePublisher],["current",text.publisher]]){
 for(const [i,d] of api[version].entries()){
  ck("api."+version+"."+i+".header_span",source.slice(d.start_utf16,d.header_end_utf16)===d.header);
  ck("api."+version+"."+i+".definition_span",source.slice(d.start_utf16,d.end_utf16)===d.definition);
  ck("api."+version+"."+i+".containment",d.start_utf16<=d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);
  ck("api."+version+"."+i+".header_pin",pinEq(G.textPin(d.header),d.header_pin));
  ck("api."+version+"."+i+".definition_pin",pinEq(G.textPin(d.definition),d.definition_pin));
 }
}
for(let i=0;i<11;i++){ck("unchanged.header."+i,parsedOld[i].name===parsedNew[i].name&&parsedOld[i].header===parsedNew[i].header);if(parsedOld[i].name!=="main")ck("unchanged.whole_body."+parsedOld[i].name,parsedOld[i].definition===parsedNew[i].definition);}
const assertLines=s=>s.split("\n").filter(x=>/^\s*assert /.test(x));
ck("guards.every_publisher_assertion_exact",eq(assertLines(text.baselinePublisher),assertLines(normalize(text.publisher))));
const region=(s,a,z)=>s.slice(s.indexOf(a),s.indexOf(z,s.indexOf(a)));
const loop=s=>region(s,"        for aid in sorted(EXPECTED):","        flush()\n        STATE.update(status=");
ck("archive.complete4545_byte_loop_exact",loop(text.publisher)===loop(text.baselinePublisher)&&G.textPin(loop(text.publisher)).bytes===4545);
const oldMain=parsedOld.find(d=>d.name==="main").definition,newMain=parsedNew.find(d=>d.name==="main").definition;
ck("publisher.fixed_globals_unchanged",normalize(text.publisher.slice(0,text.publisher.indexOf("class NoRedirect")))==text.baselinePublisher.slice(0,text.baselinePublisher.indexOf("class NoRedirect")));
ck("publisher.main_setup_unchanged",normalize(region(newMain,"def main():","    try:\n"))===region(oldMain,"def main():","    try:\n"));
ck("publisher.archive_and_success_tail_unchanged",region(newMain,"        pending = []","    except BaseException as error:")===region(oldMain,"        pending = []","    except BaseException as error:"));
ck("publisher.failure_status_and_finally_unchanged",newMain.slice(newMain.indexOf('        STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY",'))===oldMain.slice(oldMain.indexOf('        STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY",')));
const expectedBlock=region(text.publisher,"EXPECTED = {","\nPREFIX = ");
ck("original_tuple.exact",expectedBlock===region(text.baselinePublisher,"EXPECTED = {","\nPREFIX = "));
ck("original_tuple.receipt_then_data",expectedBlock.indexOf("18085403579")<expectedBlock.indexOf("18085938330")&&expectedBlock.includes('18085403579: (379, "ec437b40864f1ed62b210d5e662de453c673e7782a69b9e9e311021f963d46c8", "original_upload_receipt")')&&expectedBlock.includes('18085938330: (114220386, "0bc047c7d8a42fb466d1247fb80792d9340dee449b6a190d2f75980edfa5ac48", "original_output")'));
const expectedFailure={run:52378518677,job:162012701265,head:"1d2cc28f41fd9656d0aee1492bf3d7d9e9f0c2af",collector:"4b3346d6e7fe17b50d51b9dff3cbf6541a52b3f0"};
ck("failure.exact_original_subject",failure.original_run===expectedFailure.run&&failure.original_job===expectedFailure.job&&failure.original_head===expectedFailure.head&&failure.original_attempt===1);
ck("failure.exact_collector_source",failure.publisher_commit===expectedFailure.collector&&failure.publisher_run===52386870382&&failure.publisher_source_sha256===pins.baselinePublisher.sha256);
ck("failure.no_base_tree",!Object.prototype.hasOwnProperty.call(failure,"base_tree")&&!Object.prototype.hasOwnProperty.call(failure,"current_tree"));
for(const k of ["artifacts","files","trees","uploads"])ck("failure.empty_"+k,Array.isArray(failure[k])&&failure[k].length===0);
ck("failure.assertion_only_known",failure.error_type==="AssertionError"&&failure.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY");
ck("failure.guard_exact",pinEq(guard.failure_receipt,pins.failureReceipt)&&pinEq(guard.publisher,pins.baselinePublisher)&&guard.actual_failure_predicate==="UNKNOWN_ASSERTION_BEFORE_BASE_TREE_ASSIGNMENT");
ck("failure.permanent_no_repeat",guard.collector.state==="FAILED_NO_REPEAT"&&guard.ownlog.state==="CONSUMED_FOREVER_DO_NOT_REQUEST_AGAIN");
ck("failure.originals_exactly_two_unrequested",guard.originals.length===2&&guard.originals[0].id===18085403579&&guard.originals[1].id===18085938330&&guard.originals.every(r=>r.state==="UNREQUESTED_PROVEN_BY_ORIGINAL_FAILURE_RECEIPT_AND_CONTROL_FLOW"));
const baseIndex=text.baselinePublisher.indexOf('        STATE["base_tree"] = tree'),loopIndex=text.baselinePublisher.indexOf("        for aid in sorted(EXPECTED):");
ck("failure.static_dominance",baseIndex>0&&baseIndex<loopIndex&&text.baselinePublisher.indexOf("data = download(aid)")>loopIndex);
const download=parsedOld.find(d=>d.name==="download").definition;
ck("failure.artifact_record_before_zip",download.indexOf('STATE["artifacts"].append(record); save()')<download.indexOf('"/zip", redirect=True)'));
ck("failure.atomic_state_preservation",parsedOld.find(d=>d.name==="save").definition.includes('temp.replace(RECEIPT)')&&oldMain.includes('except BaseException as error:')&&oldMain.includes('error_type=type(error).__name__'));
const stageNames=["current_run_metadata","workflow_run_uniqueness","original_run_metadata","original_job_metadata","publisher_commit_metadata","complete_before_original_artifact_request"];
let prev=-1;for(const stage of stageNames){const at=newMain.indexOf('"'+stage+'"');ck("observations.ordered_stage."+stage,at>prev&&at<newMain.indexOf("        pending = []"));prev=at;}
for(const [field,allowed] of [["current",["id","head_sha","head_branch","path","run_attempt","workflow_id"]],["original",["id","head_sha","head_branch","path","run_attempt","status","conclusion"]]]){
 const exact='STATE["preflight"]["'+field+'"] = {k: '+field+'.get(k) for k in\n            ('+allowed.map(k=>'"'+k+'"').join(", ")+')}';
 ck("observations."+field+".selected_public_fields",newMain.includes(exact));
}
ck("observations.prior_bounded_existing_endpoint",newMain.includes('"&per_page=100"')&&newMain.includes('for row in prior.get("workflow_runs", [])]'));
ck("observations.jobs_selected_fields",newMain.includes('("id", "run_id", "run_attempt", "status", "conclusion")} for row in jobs.get("jobs", [])]'));
ck("observations.commit_sha_tree_only",newMain.includes('STATE["preflight"]["publisher_commit"] = {"sha": source.get("sha"), "tree": source.get("tree")}'));
ck("observations.metadata_response_cap",parsedNew.find(d=>d.name==="request").definition.includes("r.read(8 * 1024**2 + 1)")&&parsedNew.find(d=>d.name==="request").definition.includes("assert len(data) <= 8 * 1024**2"));
ck("observations.no_added_request_calls",text.publisher.match(/\brequest\(/g).length===text.baselinePublisher.match(/\brequest\(/g).length);
const exceptionNew=region(newMain,"        trace = []",'        STATE.update(status="FAILED_');
ck("exceptions.only_function_line",exceptionNew.includes('trace.append({"function": frame.tb_frame.f_code.co_name, "line": frame.tb_lineno})')&&!exceptionNew.includes("f_locals")&&!exceptionNew.includes("f_globals")&&!exceptionNew.includes("str(error)")&&!exceptionNew.includes("TOKEN"));
ck("exceptions.finite_traceback_walk",exceptionNew.includes("frame = error.__traceback__")&&exceptionNew.includes("while frame is not None:")&&exceptionNew.includes("frame = frame.tb_next")&&exceptionNew.includes('STATE["exception_locations"] = trace'));
ck("workflow.only_selected_changes",normalize(text.workflow).replace("p.stat().st_size == 16877","p.stat().st_size == 15260").replace(pins.publisher.sha256,pins.baselinePublisher.sha256)===text.baselineWorkflow);
ck("workflow.actual_bytes_guard",text.workflow.includes("assert p.stat().st_size == "+pins.publisher.bytes));
ck("workflow.actual_digest_guard",text.workflow.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+pins.publisher.sha256+"'"));
ck("workflow.new_branch_path",text.workflow.includes("branches: [research/"+newNamespace+"]")&&text.workflow.includes(".github/workflows/research-"+newNamespace+".yml"));
ck("workflow.sparse_publisher_only",text.workflow.includes("/research/ci/"+newCI+"/publish_original_artifacts.py"));
ck("resources.cpu_memory_wall_preserved",text.publisher.includes("resource.RLIMIT_AS, (1024**3, 1024**3)")&&text.publisher.includes("resource.RLIMIT_CPU, (600, 600)")&&text.publisher.includes("signal.setitimer(signal.ITIMER_REAL, 1200)")&&text.workflow.includes("timeout --signal=TERM --kill-after=30s 1260s"));
ck("resources.archive_caps_preserved",text.publisher.includes("MAX_EXPANDED = 512 * 1024**2")&&text.publisher.includes("MAX_MEMBER = 64 * 1024**2")&&text.publisher.includes("PART = 4 * 1024**2"));
ck("original_requests.only_existing_sorted_loop",loop(text.publisher).includes("for aid in sorted(EXPECTED):")&&parsedOld.find(d=>d.name==="download").definition===parsedNew.find(d=>d.name==="download").definition);
ck("mutations.immutable_objects_only",parsedNew.find(d=>d.name==="request").definition.includes('assert path in ("/git/blobs", "/git/trees")')&&text.workflow.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
ck("boundary.exact_guard_pin",pinEq(boundary.originals_still_unrequested_proven_by,pins.originalGuard));
ck("boundary.no_cause_claim",boundary.reason.includes("cannot reconstruct the exact failing runtime response")&&boundary.old_collector_retry===false&&boundary.original_loop_exact===true);
const derived=eval("("+text.generator+")")({publisher:text.baselinePublisher,workflow:text.baselineWorkflow},edits,G,parse);
ck("reproduction.publisher",derived.publisher===text.publisher);
ck("reproduction.workflow",derived.workflow===text.workflow);
ck("reproduction.inverse_edits",eq(derived.edits,inverse.edits));
ck("reproduction.full_API_arrays",eq(derived.api.baseline,api.baseline)&&eq(derived.api.current,api.current));
ck("reproduction.author73",eq(derived.checks,authorChecks.checks)&&authorChecks.passed===73&&authorChecks.failed===0);
const failed=checks.filter(c=>!c.pass);
return{schema:"p196.q14-collector02.genuine-core-checks.v1",status:failed.length?"FAIL":"PASS_CONTROLS_PENDING_CANDIDATE_CUSTODY",passed:checks.length-failed.length,failed:failed.length,checks,full_definition_count:11,unchanged_non_main_bodies:10,edit_groups:12,unchanged_archive_loop_bytes:4545,author73_reproduced_separately:true,old_collector_failure_predicate:"UNKNOWN",old_original_zip_requests:0,original_tuple_order:[18085403579,18085938330],production_python_executed:false,original_requests:0,ownlog_requests:0,ref_actions:0,runtime_actions:0};
})
