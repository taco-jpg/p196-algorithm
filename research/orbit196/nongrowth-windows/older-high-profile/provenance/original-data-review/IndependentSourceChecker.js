function checkOlderHighOriginalDataIndependentSource(I,U){
"use strict";
const checks=[],ok=(v,m)=>{if(!v)throw Object.assign(new Error("OlderHigh DATA source peer: "+m),{checks});checks.push({label:m,pass:true});};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b,m)=>ok(JSON.stringify(canon(a))===JSON.stringify(canon(b)),m);
const auth=(w,m)=>{ok(w&&typeof w.body==="string"&&w.record,"Complete whole body "+m);U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,m);return w.record;};
const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const has=(s,t,m)=>ok(s.includes(t),m),none=(s,t,m)=>ok(!s.includes(t),m);
ok(I.schema==="p196-older-high-data-independent-source-input-v1","Independent source input");
auth(I.author_input,"complete source assembly");auth(I.supplement,"complete independent supplement");
const A=JSON.parse(I.author_input.body),S=JSON.parse(I.supplement.body);
auth(A.full_inverse,"full source inverse");auth(A.source_correction,"positioned import correction");
const F=JSON.parse(A.full_inverse.body),C=JSON.parse(A.source_correction.body);
const pool={...F.body_pool,...A.support_pool,...C.body_pool};
for(const [sha,w]of Object.entries(pool))ok(auth(w,"source pool "+sha).computed_git_blob===sha,"Exact source pool Git "+sha);
const by=r=>{ok(!!pool[r.computed_git_blob],"Complete source reference "+r.computed_git_blob);return pool[r.computed_git_blob].body;};
const role=k=>by(A.roles[k]);
for(const [k,r]of Object.entries(A.roles))eq(auth(pool[r.computed_git_blob],"role "+k),r,"Exact selected source role "+k);
for(const k of ["author_index","author_review","author_checks","contract","recipe","approval_template","clearance_template","history"])auth(S[k],k);
const X=JSON.parse(S.author_index.body),contract=JSON.parse(S.contract.body),approval=JSON.parse(S.approval_template.body),clearance=JSON.parse(S.clearance_template.body),history=JSON.parse(S.history.body);
eq(X.selected,Object.fromEntries(["controller","spec","workflow","inactive"].map(k=>[k,A.roles[k]])),"Final sole author source selections");
ok(X.source_check_count===280&&history.source_checker_invocations===2&&history.runtime_invocations===0&&history.provider_requests===0&&history.decoder_invocations===0,"Author233 and corrected280 preserved without replay");
ok(history.concrete_correction.includes("global hashlib import"),"Initial233 import omission and correction are explicit");
ok(F.pair_count===13&&F.stage_count===4&&F.position_count===4&&F.pairs.length===13,"Complete13-pair construction with four source replacements");
let mut=0,copies=0;
for(const p of F.pairs){
 const a=by(p.before_record),b=by(p.after_record);
 eq(p.forward_source_record,p.after_record,"Exact forward source record "+p.path);eq(p.inverse_source_record,p.before_record,"Exact inverse source record "+p.path);
 if(p.mode==="COPY"){copies++;ok(p.steps.length===0&&a===b,"Literal reused file "+p.path);}
 else{mut++;ok(p.mode==="MUTATION"&&p.steps.length===1,"One complete replacement "+p.path);const q=p.steps[0];
 ok(q.operation==="REPLACE_COMPLETE_SOURCE"&&q.before_offset===0&&q.after_offset===0&&q.removed===a&&q.inserted===b&&q.before_length===a.length&&q.after_length===b.length,"Whole replacement both directions "+p.path);}
}
ok(mut===4&&copies===9,"Four rewritten outer documents and nine literal source/helper/authority copies");
ok(C.pair_count===3&&C.stage_count===4&&C.position_count===4,"Separate import correction3/4/4");
let stages=0;
for(const p of C.pairs){
 let state=by(p.before_record);
 for(const t of p.steps){
  stages++;eq(U.rawIdentity(U.utf8Encode(state)),t.before_record,"Correction before body "+p.path);
  ok(state.slice(t.offset,t.offset+t.removed.length)===t.removed,"Correction exact removed span "+p.path);
  const next=state.slice(0,t.offset)+t.inserted+state.slice(t.offset+t.removed.length);
  eq(U.rawIdentity(U.utf8Encode(next)),t.after_record,"Correction after body "+p.path);
  ok(next.slice(0,t.offset)+t.removed+next.slice(t.offset+t.inserted.length)===state,"Correction inverse exact "+p.path);state=next;
 }
 ok(state===by(p.after_record),"Correction final full body "+p.path);
}
ok(stages===4,"All four narrow correction stages checked");
const cp=C.pairs.find(p=>p.path==="older_high_data.py");
ok(cp.steps.length===1&&cp.steps[0].removed==="import contextlib\n"&&cp.steps[0].inserted==="import contextlib\nimport hashlib\n","Only missing global hashlib import added to executable data source");
const H=role("controller"),spec=JSON.parse(role("spec")),W=role("workflow"),inactive=JSON.parse(role("inactive")),T=role("transport"),G=role("gate"),E=role("exporter"),D=role("generic_decoder");
const admission=JSON.parse(role("admission")),projection=JSON.parse(role("projection")),compact=JSON.parse(role("compact_authority")),parentSpec=JSON.parse(role("parent_spec")),producer=JSON.parse(role("producer_spec"));
eq(spec.parent,parentSpec.parent,"Literal previously reviewed parent boundary");eq(spec.producer,parentSpec.producer,"Literal compact producer boundary");eq(spec.compact_intake,parentSpec.compact_intake,"Literal compact intake boundary");eq(producer.reusable_compact,spec.producer.compact,"Exact original compact writer contract");
ok(spec.mode==="RECOVER_ORIGINAL_ADMITTED_BYTES_NO_NATIVE"&&spec.project_files===2&&spec.expected_raw_files===3,"Only two admitted DATA payloads and one receipt");
for(const k of ["native_processes","runtime_installations","project_object_rebuilds","physical_inner_archive_copies"])ok(spec[k]===0,"No extra DATA scope "+k);
ok(spec.whole_wrapper_copies===1&&spec.ilean_synthesized===false,"One retained wrapper and no .ilean synthesis");
const target=spec.target;
ok(target.module==="P196.Direct196Nongrowth.OlderHighAdjacentBounds"&&target.source.bytes===8444&&target.object.bytes===1197056,"Exact admitted module and original sizes");
eq(target.source,A.roles.selected_source,"Exact prior accepted source body");
ok(target.source.computed_git_blob==="5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"&&target.object.computed_git_blob==="7e968c811e683c33ea26a4c5d7c9d07e1a401acb","Exact source/object selected identity");
ok(admission.status==="ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS"&&admission.original_terminal_conclusion==="failure","Original completed-prefix admission stays distinct from failed batch");
eq(admission.execution,projection.execution,"Genuine admission/projection historical execution");
eq(pin(admission.accepted_context_projection_record),A.roles.projection,"Closed Root authority exact projection");
const admitted=admission.accepted_modules[target.module];
eq(admitted.completed_stages,["01-compile","02-replay","03-audit"],"Already completed original triple");
ok(admitted.endpoints.length===5&&admitted.full_explicit_arguments===69,"Existing five full endpoints/69 arguments, no new credit");
for(const k of ["source","object"]){
 eq(pin(admitted[k]),target[k],"Root admitted exact "+k);
 eq(pin(projection.accepted_context[target[k+"_path"]]),target[k],"Accepted projection exact "+k);
 eq(pin(projection.original_stage09_context[target[k+"_path"]]),target[k],"Original stage09 exact "+k);
}
ok(projection.original_files===17&&projection.accepted_files===11&&projection.original_context_mutated===false,"Original17 and accepted11 projections preserved");
ok(!Object.keys(projection.original_stage09_context).some(n=>n.endsWith(".ilean"))&&!Object.keys(projection.accepted_context).some(n=>n.endsWith(".ilean")),"No .ilean observation is invented");
eq(compact.execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,spec.parent[k]])),"Exact failed408 runtime-custody execution");
eq(Object.fromEntries(["id","bytes","sha256"].map(k=>[k,compact.compact_artifact[k]])),spec.parent.artifact,"Exact separately declared DATA wrapper metadata");
for(const k of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])eq(pin(compact[k]),spec.parent[k],"Closed compact reported record "+k);
ok(spec.source_file_count===9&&spec.source_preflight_count===12&&spec.source_runtime_file_count===13&&spec.source_files.length===9&&new Set(spec.source_files.map(r=>r.path)).size===9,"9 supplied/12 preflight/13 inactive runtime source closure");
for(const [k,row]of Object.entries(spec.fixed_files))eq(row.record,A.roles[k],"Exact fixed helper/authority role "+k);
ok(A.roles.gate.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&A.roles.exporter.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","Literal checked gate byte helpers and raw exporter");
ok(A.roles.generic_decoder.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Literal generic raw decoder, uninvoked");
for(const k of ["controller","spec","workflow"])eq(approval.selected[k],A.roles[k],"Root approval selects exact "+k);
eq(approval.target,target,"Root approval selects exact prior admitted pair");
ok(approval.status==="SOURCE_TEMPLATE_NOT_ROOT_APPROVED"&&approval.independent_source_review===null&&approval.source_checks_record===null,"Root approval template remains incomplete");
ok(clearance.status==="UNBOUND_SEPARATE_DATA_FIRST_INTAKE_TEMPLATE"&&clearance.base_commit===null&&clearance.fresh_terminal_metadata_record===null&&clearance.fresh_artifact_metadata_record===null&&clearance.observed_at_utc===null,"Fresh DATA-only clearance remains unbound");
eq(clearance.parent_artifact,spec.parent.artifact,"First-DATA clearance exact original wrapper");
ok(clearance.data_intake_requests===0&&clearance.archive_body_held===false&&clearance.no_closed_log_or_native_replay===true,"New DATA intake distinct from any earlier runtime consumption");
ok(inactive.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>inactive[k]===null),"Current activation remains NULL/inactive");
for(const [k,r]of [["controller_git_blob","controller"],["spec_git_blob","spec"],["workflow_git_blob","workflow"]])ok(inactive[k]===A.roles[r].computed_git_blob,"Inactive exact source pin "+k);
for(const f of [
'activation["state"] == "ROOT_BOUND_SINGLE_DATA_ONLY_OLDER_HIGH_EXTRACTION"',
'[source["source_commit"],activation["base_commit"]]',
'{w["active_path"]:"A",w["activation_path"]:"M"}',
'"status","--porcelain=v1","--untracked-files=all"',
'state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None',
'review["schema"] == "p196-root179-older-high-data-source-approval-v1"',
'review["status"] == "ROOT_APPROVED_SINGLE_DATA_ONLY_EXTRACTION"',
'review["selected"] == {"controller":own,"spec":identity(raw),"workflow":wr}',
'clearance["status"] == "FRESH_ORIGINAL_COMPACT_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED"',
'clearance["base_commit"] == activation["base_commit"]',
'clearance["data_intake_requests"] == 0 and clearance["archive_body_held"] is False'
])has(H,f,"Strict source/approval/two-path activation "+f);

const main=H.slice(H.indexOf("def main():")),response=H.slice(H.indexOf("    def response_parent("),H.indexOf("    def acquire("));
ok(main.indexOf('token = os.environ.pop("GH_TOKEN","")')>=0&&main.indexOf('token = os.environ.pop("GH_TOKEN","")')<main.indexOf("source_preflight(spec,raw)"),"Bearer removed before read-only Git subprocesses");
ok(main.indexOf("source_preflight(spec,raw)")<main.indexOf("host.current_job(token)")&&main.indexOf("host.current_job(token)")<main.indexOf("host.acquire(token)")&&main.indexOf("host.acquire(token)")<main.indexOf("host.authenticate_reusable177(path)"),"Source/authority then metadata then single acquisition then authentication");
has(main,"finally:\n        token = None","Bearer local reference cleared after request scope");
has(H,'self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}',"Separate request-intent counters");
for(const k of ["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"]){has(H,'self.counts["'+k+'"] == 0',"Single attempted request "+k);has(H,'self.counts["'+k+'"] = 1',"Intent precedes request "+k);}
has(H,'os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW',"Exclusive nofollow original file creation");
has(H,'require(not self.out.exists() and not self.out.is_symlink()',"Once-only fresh DATA output root");
has(response,'require(error.code == 302',"One exact original artifact redirect");
has(response,'parts.scheme == "https"',"HTTPS-only storage");
has(response,"parts.username is None and parts.password is None and parts.port in (None, 443)","Storage URL credential/port constraints");
for(const host of [".blob.core.windows.net",".githubusercontent.com",".amazonaws.com"])has(response,'parts.hostname.endswith("'+host+'")',"Bounded storage domain "+host);
has(response,'headers={"User-Agent": "p196-older-high-original-data"}',"No bearer forwarded to object storage");
ok((response.match(/build_opener\(NoRedirect\(\)\)/g)||[]).length===2,"Endpoint/storage do not follow redirect chains");
has(T,'return {"type": "HTTPError", "status_code": code, "message": "Bounded HTTP request failed"}',"HTTP diagnostic strips secret URL/header");
has(T,'return {"type": "URLError", "message": "Bounded network transfer failed"}',"Network diagnostic strips secret URL/header");
for(const f of ['total <= art["bytes"]','total == art["bytes"] and digest.hexdigest() == art["sha256"]','self.archive_record["sha256"] == art["sha256"]','partial.chmod(0o444)','partial.rename(final)'])has(H,f,"Whole-wrapper exact-byte boundary "+f);
eq(spec.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"],"Exactly two wrapper regular members");
ok(spec.compact_intake.wrapper_regular_files===2&&spec.compact_intake.inner_archive_virtual===true&&spec.compact_intake.whole_wrapper_copies===1&&spec.compact_intake.physical_inner_archive_copies===0,"One wrapper file with only a virtual inner ZIP");
ok(spec.compact_intake.full_inner_inventory_required===true&&spec.compact_intake.unlisted_member_allowed===false&&spec.compact_intake.creation_only_allowed_for_intake===false&&spec.compact_intake.failed_or_omitted_creation_allowed_for_intake===false,"Full inner inventory and no unusable compact promotion");
for(const f of ['if set(physical) != names:','len(candidates) == 1','creation["created"] is creation["usable_compact"] is True','creation["failure"] is None','self.inner_archive_record = self.stream_member(outer,members[cfg["archive_file"]],p["inner_archive_record"])','view = h.TimedSeekReader(stream,p["inner_archive_record"]["bytes"],self.remaining)','with zipfile.ZipFile(view,"r") as inner:','all(info.compress_type == zipfile.ZIP_STORED for info in physical.values())','set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name}','complete_record(record,"Compact member "+name)','payload == binding["selected_payload_bytes"] == creation["selected_payload_bytes"]','for name,record in sorted(files.items()):','destination = self.out/safe_relative(selected[name]) if name in selected else None','actual = self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)','self.validate_compact_originals(binding,creation,files)','self.current_parent_authenticated = True'])has(H,f,"Whole virtual-inner authentication "+f);
for(const f of ['info.orig_filename == info.filename','name not in names and not info.flag_bits & 1','stat.S_IFREG','not (set(members) & directories)','count <= info.file_size','expected_record(rec, projected(expected)','source.read(self.spec["limits"]["chunk_bytes"])','stream.seekable()','0 <= target <= self.size'])has(T,f,"Literal safe archive helper "+f);
has(T,'all(x not in ("", ".", "..") for x in p.parts)',"No path traversal");
has(T,'str(p) == name',"No normalized path aliases");
for(const f of ['expected_record(files[member],target[role]','object_member in binding["accepted_object_members"]','target["module"] in binding["worker_completed_prefix_modules"]','target["object_path"][:-6]+".ilean" not in files','file_record(self.out/"selected"/safe_relative(relative)','file_record(path,p["artifact"]["bytes"],tick=self.remaining)'])has(H,f,"Exact admitted pair and final byte reauthentication "+f);
for(const f of ['name in primary_files','expected_record(record,projected(primary_files[name])','source["source_records"] == prod["source_records"]','"source/"+relative.replace("/","__")','job["id"] == p["job_id"] and job["run_id"] == p["run_id"]','retired["retired"] is True and retired["expanded_regular_files"] == 4672','retired["original_evidence_removed"] is False'])has(H,f,"Original compact/primary/source/job/retirement join "+f);
for(const f of ['native_processes":0','runtime_installations":0','project_object_rebuilds":0','physical_inner_archive_copies":0','new_mathematical_credit":0','ilean_synthesized":False'])has(H,f,"DATA-only receipt boundary "+f);
for(const f of ["g.StandaloneGate(","g.Original18Gate(","subprocess.run(","subprocess.Popen(","extractall(","tarfile.open(",".process_stage(",".compiler_observation(",".execute_component(","host.run("])none(H,f,"No native/runtime/unbounded extractor "+f);
has(H,'x.RawStageExporter(g,self.out,self.spec["raw_export"])',"Literal exporter called only on DATA files");
none(H,"exporter.collect_existing(","No native-bundle collection sweep");none(H,"exporter.stage(","No native-stage bundle");
has(E,'"base64": base64.b64encode(raw).decode("ascii")',"Binary olean is exported without UTF8 decoding");
has(E,'git.hexdigest() == pin["git_blob"]',"Raw exporter exact full Git identity");
has(E,'self.g.file_record(path, maximum) == original',"Raw exporter stable original epoch");
has(G,'stat_tuple(before) == stat_tuple(after_fd)',"File helper checks stable open identity");
has(D,'row.chunk_bytes<=caps.chunkBytes',"Generic decoder supports bounded selected chunk width");
has(H,'console = BoundedConsole(sys.stdout,self.spec["raw_export"]["console_max_bytes"])',"Enforced bounded total console");
has(H,'self.bytes+size <= self.maximum',"Every raw write respects console cap");
has(H,'with contextlib.redirect_stdout(console):',"Raw exporter stdout is bounded");
has(H,'members = (["selected/"+t["source_path"],"selected/"+t["object_path"]] if ok else [])+["receipts/data-extraction.json"]',"Failed extraction exports only genuine receipt");
has(H,'ok = failure is None and self.current_parent_authenticated',"Pair success requires complete parent authentication");
has(H,'return ok and report["all_expected_files_complete"]',"Success requires all three complete originals");
has(H,'"recovered_project_records":self.selected_project_records if ok else {}',"No partial-pair success claim");
has(H,'"full_raw_files_remain_in_artifact":True',"Original bytes remain retained after incomplete console");
has(H,'require(out.exists() and not out.is_symlink(),"No DATA evidence exists; no receipt is synthesized")',"No evidence synthesis after early failure");
has(H,'"request_counts_known":request_counts is not None',"Missing counters remain unknown");
has(H,'"three_original_raw_exports_complete":export is not None and export["all_expected_files_complete"] is True',"Inventory success stays separate from DATA export success");
has(H,'"current_output_artifact":None,"current_output_metadata_pending":True',"No fabricated future artifact metadata");
const lim=spec.limits,raw=spec.raw_export;
ok(lim.prepare_wall_seconds===1800&&lim.download_wall_seconds===600&&lim.http_seconds===60&&lim.collection_wall_seconds===120,"Finite DATA wall deadlines");
ok(lim.address_space_bytes===2147483648&&lim.minimum_free_bytes_before_intake===3221225472&&lim.collection_total_bytes===1073741824&&lim.nonarchive_bytes===16777216,"Finite2GiB address space, observed3GiB free space, bounded custody");
ok(raw.raw_export_max_files===3&&raw.raw_export_chunk_bytes===12288&&raw.console_max_bytes===2097152&&raw.receipt_max_bytes===131072&&raw.raw_export_wall_seconds===60,"Three files/12KiB chunks/2MiB console/128KiB receipt/60s export");
ok(target.source.bytes+target.object.bytes+raw.receipt_max_bytes===raw.aggregate_raw_bytes,"Exact worst raw aggregate bytes");
ok(target.object.bytes<raw.small_input_bytes&&raw.small_input_bytes===2097152,"Original olean fits unchanged exporter file bound");
ok(spec.output_budget.payload_upper_bound_bytes===spec.parent.artifact.bytes+lim.nonarchive_bytes&&spec.output_budget.archive_envelope_upper_bound_bytes<1073741824&&spec.output_budget.qualified_not_an_observed_output===true,"Computed output envelope remains distinct from observed output");
for(const f of ["permissions:\n  contents: read\n  actions: read","persist-credentials: false","cancel-in-progress: false","ulimit -v 2097152","timeout --signal=TERM --kill-after=3s 1830s","timeout --signal=TERM --kill-after=3s 150s","GH_TOKEN: "+String.fromCharCode(36)+"{{ github.token }}","if-no-files-found: error","compression-level: 0"])has(W,f,"Exact DATA workflow boundary "+f);
for(const k of ["controller","spec"])has(W,A.roles[k].computed_git_blob,"Workflow pins current "+k);
ok(A.current_execution===null&&A.current_originals===null&&A.current_result===null&&S.current_execution===null&&S.current_result===null&&S.current_archive_body===null,"Current DATA observations remain NULL");
ok(Object.values(spec.future).every(v=>v===null),"Future carrier/output fields NULL");
return {schema:"p196-older-high-data-independent-source-checks-v1",status:"PASS_INDEPENDENT_DATA_ONLY_OLDER_HIGH_ORIGINAL_PAIR_SOURCE",
selected:X.selected,target,author_index:S.author_index.record,input:I.author_input.record,supplement:I.supplement.record,
source_counts:{supplied:9,preflight:12,runtime:13},full_inverse:{pairs:13,complete_replacements:4,literal_copies:9},import_correction:{pairs:3,stages:4,positions:4},
current_execution:null,current_data_result:null,mathematical_admission:false,operations:{Python:0,native:0,provider_original:0,archive:0,decoder:0,actual:0,fixture:0,old_gate:0,ref:0},
qualification:"Independent complete source/inverse/interface review only; no original wrapper/object acquisition or accepted theorem replay, and no DATA execution result.",checks,check_count:checks.length};
}
