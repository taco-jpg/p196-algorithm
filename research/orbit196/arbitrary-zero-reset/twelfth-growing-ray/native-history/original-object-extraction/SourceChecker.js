function checkA0Original5971DataSource(input,U) {
"use strict";
const checks=[];
function ok(value,label){if(value!==true)throw Error(label);checks.push({label,pass:true});}
const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
const eq=(a,b)=>canon(a)===canon(b);
const seen=new Set();
function auth(w,label){ok(w&&typeof w.body==="string"&&w.record&&typeof w.record==="object",label+" whole body");const raw=U.utf8Encode(w.body,33554432),actual=U.rawIdentity(raw);ok(eq(actual,w.record),label+" exact bytes/Git/SHA");seen.add(actual.computed_git_blob);return w.body;}
function part(src,start,end){const a=src.indexOf(start),b=src.indexOf(end,a);ok(a>=0&&b>a,"Source section "+start);return src.slice(a,b);}
function includes(src,text,label){ok(src.includes(text),label);}
ok(input.schema==="p196-a0-original5971-data-source-input-v1","Exact focused source input");
const runtime=input.source_files;
ok(runtime&&Object.keys(runtime).length===15,"Complete15 runtime bodies");
for(const [path,w] of Object.entries(runtime))auth(w,"Runtime "+path);
function selected(role){const rows=Object.entries(runtime).filter(([,w])=>eq(w.record,input.selected[role]));ok(rows.length===1,"Unique selected "+role);return rows[0][1];}
const cw=selected("controller"),sw=selected("spec"),ww=selected("workflow"),aw=selected("inactive");
const c=cw.body,w=ww.body,s=JSON.parse(sw.body),a=JSON.parse(aw.body);
const api=JSON.parse(auth(input.api,"Complete API")),inverse=JSON.parse(auth(input.inverse,"Whole inverse"));
auth(input.utility,"Unchanged hash utility");auth(input.builder,"Complete construction builder");auth(input.plan,"Prior source-only DATA plan");
ok(eq(api.selected,input.selected),"API selects the exact quartet");
ok(s.schema==="p196-a0-original5971-data-spec-v1"&&s.state==="SOURCE_BOUND_DATA_ONLY_PARENT_AND_ADMISSION_FIXED","Fixed source specification state");
ok(a.state==="INACTIVE_SOURCE_ONLY"&&a.schema==="p196-a0-original5971-data-activation-v1","Inactive activation");
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance","root_document_bodies"])ok(a[key]===null,"Unbound future activation "+key);
ok(Object.keys(input.future).length===12&&Object.values(input.future).every(x=>x===null)&&eq(input.future,s.future),"All12 future observation slots remain NULL");
for(const [key,role] of [["controller_git_blob","controller"],["spec_git_blob","spec"],["workflow_git_blob","workflow"]])ok(a[key]===input.selected[role].computed_git_blob,"Inactive selected "+role);
ok(a.parent_artifact_id===18006536331&&a.workflow_path===s.workflow.active_path,"Exact original target artifact and future workflow");
ok(s.source_file_count===11&&s.source_preflight_count===14&&s.source_runtime_file_count===15&&s.source_files.length===11,"Exact11/14/15 source closure");
ok(eq(s.source_files.map(x=>x.path).sort(),Object.values(s.fixed_files).map(x=>x.path).sort()),"Fixed roles and supplied paths bijection");
for(const [role,row] of Object.entries(s.fixed_files)){ok(runtime[row.path]&&eq(runtime[row.path].record,row.record),"Fixed whole role "+role);}
for(const path of Object.keys(runtime))ok(path.startsWith(s.workflow.packet_directory+"/"),"Separate source namespace "+path);
ok(inverse.pair_count===4&&inverse.pairs.length===4,"Four complete donor/current pairs");
ok(inverse.runtime_paths_are_new_creations===true&&inverse.donor_paths_modified===false,"Donor paths stay intact");
ok(eq(inverse.runtime_files,runtime),"Inverse retains every current runtime body");
for(const [pin,b] of Object.entries(inverse.complete_intermediate_bodies)){auth(b,"Full intermediate "+pin);ok(pin===b.record.computed_git_blob,"Intermediate key identity");}
for(const pair of inverse.pairs){auth(pair.before,"Donor "+pair.role);auth(pair.after,"Current "+pair.role);ok(eq(pair.after.record,input.selected[pair.role]),"Pair selected "+pair.role);}
ok(inverse.stage_count===33&&inverse.position_count===80&&inverse.stages.length===33,"Exact33 stages and80 positioned spans");
for(const stage of inverse.stages){
 const before=inverse.complete_intermediate_bodies[stage.before_record.computed_git_blob],after=inverse.complete_intermediate_bodies[stage.after_record.computed_git_blob];
 ok(before&&after&&eq(before.record,stage.before_record)&&eq(after.record,stage.after_record),"Stage complete endpoints "+stage.label);
 let value=before.body;
 for(const position of [...stage.positions].sort((a,b)=>b-a)){ok(Number.isSafeInteger(position)&&position>=0&&value.slice(position,position+stage.old_text.length)===stage.old_text,"Exact forward span "+stage.label+" "+position);value=value.slice(0,position)+stage.new_text+value.slice(position+stage.old_text.length);}
 ok(value===after.body,"Forward source reconstruction "+stage.label);
 let reverse=after.body,delta=0,adjusted=[];
 for(const position of stage.positions){adjusted.push(position+delta);delta+=stage.new_text.length-stage.old_text.length;}
 for(const position of adjusted.reverse()){ok(reverse.slice(position,position+stage.new_text.length)===stage.new_text,"Exact inverse span "+stage.label+" "+position);reverse=reverse.slice(0,position)+stage.old_text+reverse.slice(position+stage.new_text.length);}
 ok(reverse===before.body,"Reverse source reconstruction "+stage.label);
}
for(const role of ["controller","workflow","spec","inactive"]){
 const stages=inverse.stages.filter(x=>x.role===role),pair=inverse.pairs.find(x=>x.role===role);
 ok(stages.length>0&&eq(stages[0].before_record,pair.before.record)&&eq(stages.at(-1).after_record,pair.after.record),"Complete "+role+" chain endpoints");
 for(let i=1;i<stages.length;i++)ok(eq(stages[i-1].after_record,stages[i].before_record),"Unbroken "+role+" stage "+i);
}
ok(input.construction_error.ordinal===1&&input.construction_error.selected_source_saved===false&&input.construction_error.native_calls===0&&input.construction_error.provider_original_requests===0,"First stopped construction preserved");
ok(inverse.selected_construction_ordinal===2&&inverse.preseal_namespace_correction.pairs.length===3,"Later narrow schema correction preserved");
const donor=inverse.pairs.find(x=>x.role==="controller").before.body;
ok(part(c,"def root_document(","def source_preflight(")===part(donor,"def root_document(","def source_preflight("),"Reviewed canonical inline Root-document parser unchanged");
ok(part(c,"def verified_module(","h = verified_module(")===part(donor,"def verified_module(","h = verified_module("),"Reviewed exact helper loading unchanged");
ok(part(c,"class BoundedConsole:","def collect(")===part(donor,"class BoundedConsole:","def collect("),"Reviewed console cap unchanged");
const expectedHelpers={transport:"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5",gate:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91"};
for(const [role,pin] of Object.entries(expectedHelpers))ok(s.fixed_files[role].record.computed_git_blob===pin,"Literal unchanged helper "+role);
ok(c.includes('SPEC_GIT = "'+sw.record.computed_git_blob+'"'),"Controller binds exact specification");
for(const [key,val] of Object.entries(s.workflow)){if(key==="packet_directory")continue;ok(typeof val==="string"&&val.length>0,"Bound workflow "+key);}
includes(w,cw.record.computed_git_blob,"Workflow authenticates controller");
includes(w,sw.record.computed_git_blob,"Workflow authenticates specification");
includes(w,"fetch-depth: 2","Known shallow checkout retained");
includes(w,"persist-credentials: false","Git credentials not persisted");
includes(w,"contents: read\n  actions: read","Read-only provider permissions");
includes(w,'GH_TOKEN: \${{ github.token }}',"Scoped action token only at extract step");
includes(w,"ulimit -v 2097152","2GiB address-space bound");
includes(w,"timeout --signal=TERM --kill-after=3s 1830s","Finite extraction watchdog");
includes(w,"timeout --signal=TERM --kill-after=3s 150s","Finite collection watchdog");
includes(w,"if: always()","Partial custody retained on failure");
includes(w,"compression-level: 0","Uncompressed output archive");
ok(!w.includes("lean ")&&!w.includes("lake ")&&!w.includes("lean4checker"),"Workflow has no native command");
const gate=part(c,"def source_preflight(","class A0Original5971Data");
includes(gate,'activation["state"] == "ROOT_BOUND_SINGLE_DATA_ONLY_A0_5971_EXTRACTION"',"Inactive guard before requests");
includes(gate,'review["schema"] == "p196-root179-a0-original5971-data-source-approval-v1"',"Dedicated Root source approval");
includes(gate,'clearance["schema"] == "p196-root179-a0-original5971-data-first-intake-clearance-v1"',"Dedicated Root DATA clearance");
includes(gate,'clearance["data_intake_requests"] == 0 and clearance["archive_body_held"] is False',"Fresh separately unrequested intake");
includes(gate,'clearance["no_closed_log_or_native_replay"] is True',"Closed old operations preserved");
includes(gate,'{w["active_path"]:"A",w["activation_path"]:"M"}',"Exact two-path activation");
includes(gate,'root_document_bodies=None',"Inactive full-document projection");
includes(gate,'["status","--porcelain=v1","--untracked-files=all"]',"Clean checkout required");
includes(c,'token = os.environ.pop("GH_TOKEN","")',"Token removed before Git subprocesses");
includes(c,'headers={"User-Agent": "p196-a0-original5971-data"}',"Storage request has no bearer");
includes(c,'urllib.request.build_opener(NoRedirect())',"No redirect token forwarding");
includes(c,'self.counts["parent_archive_endpoint_requests"] == 0',"Archive endpoint once-only guard");
includes(c,'self.counts["parent_storage_transfers"] == 0',"Storage transfer once-only guard");
includes(c,'self.counts["current_job_metadata_requests"] == 0',"Current job metadata once-only guard");
includes(c,'O_EXCL | os.O_NOFOLLOW',"Exclusive no-follow writes");
includes(c,'not self.out.exists() and not self.out.is_symlink()',"Once-only output directory");
ok(!c.includes("extractall(")&&!c.includes(".extract(")&&!c.includes("TimedSeekReader")&&!c.includes("shutil.copy"),"No nested extraction or physical archive duplication");
ok(!c.includes("gate.run(")&&!c.includes("execute_component(")&&!c.includes("materialize_runtime("),"No accepted native/runtime execution path");
const arch=part(c,"    def authenticate_primary(","    def validate_primary_originals(");
ok(arch.indexOf("Whole original archive must be authenticated before ZIP inspection")<arch.indexOf('with zipfile.ZipFile(path,"r")'),"Whole archive identity precedes ZIP open");
ok(arch.indexOf('p["primary_binding_record"]')<arch.indexOf('files = binding["files"]'),"Exact binding identity precedes inventory use");
includes(arch,'set(members) == set(files)|{policy["binding_member"]}',"Complete binding/member bijection");
includes(c,'require(len(candidates) == 1',"Unique complete upload namespace");
const transport=runtime[s.fixed_files.transport.path].body,exporter=runtime[s.fixed_files.exporter.path].body;
includes(transport,'info.orig_filename == info.filename',"Literal helper rejects ambiguous ZIP names");
includes(transport,'name not in names and not info.flag_bits & 1',"Literal helper rejects duplicate/encrypted ZIP leaves");
includes(transport,'ZIP contains a link or special file',"Literal helper rejects ZIP links/special files");
includes(arch,'for name in sorted(files):',"Every original payload leaf is streamed");
includes(arch,'destination = self.out/selections[name][0] if name in selections else None',"Only admitted pair has materialization destinations");
includes(arch,'self.validate_primary_originals(originals,files)',"Full saved original execution join");
ok(arch.indexOf("for name in sorted(files):")<arch.indexOf("self.current_parent_authenticated = True"),"Complete streaming precedes pair acceptance");
includes(arch,'prod["source_snapshot_prefix"]+name',"Producer snapshots preserve repository-relative paths");
includes(arch,'{name for name in files if name.startswith(prod["context_prefix"])} == set(context)',"Exact original81 context membership");
includes(arch,'expected_record(files[prod["native_evidence_prefix"]+name],record',"Original native24 pins preserved");
includes(arch,'self.authorities["admission"]["separate_original_records"]',"Separate original2 pins preserved");
const finish=part(c,"    def finish(self,failure):","class BoundedConsole:");
includes(finish,'ok = failure is None and self.current_parent_authenticated',"Partial output never authenticates complete pair");
includes(finish,'if ok else [])+["receipts/data-extraction.json"]',"Failure export is actual receipt only");
includes(finish,'x.RawStageExporter(g,self.out,self.spec["raw_export"])',"Exact existing exporter reused");
includes(finish,'exporter.required(member)',"Only explicit selected raw members are exported");
ok(!finish.includes("collect_existing("),"No unrelated exporter scan");
includes(finish,'projection["complete_original_final_epoch"]',"Historical full epoch remains separate");
includes(finish,'"new_mathematical_credit":0',"DATA operation adds no theorem credit");
includes(finish,'"ilean_requested":False,"ilean_synthesized":False',"No new .ilean claim or reconstruction");
for(const marker of api.output.markers)includes(c,marker,"Declared DATA marker "+marker);
for(const marker of api.raw_export.markers)includes(exporter,marker,"Literal generic raw marker "+marker);
ok(api.raw_export.members.length===3&&api.raw_export.expected_success_files===3,"Pair plus original receipt only");
const t=s.target,p=s.parent,lim=s.limits;
ok(t.module==="P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&t.source_path===t.module.replaceAll(".","/")+".lean"&&t.object_path===t.module.replaceAll(".","/")+".olean","Exact selected logical paths");
ok(t.source.computed_git_blob==="83c8c006dca051780069838832fac7f66665802c"&&t.source.bytes===4326&&t.object.computed_git_blob==="5971e1670cb7a1e8888dd87c8b5ba624f4aa3b53"&&t.object.bytes===421984,"Exact original admitted pair");
ok(p.artifact.id===18006536331&&p.artifact.bytes===1310728541&&p.artifact.sha256==="e20d8e93fe12a7b007d346fbed7aa94781cea38470d6fde97337ce991bc6b79a","Exact separately declared first DATA artifact");
ok(p.primary_binding_record.computed_git_blob==="58f71458e0d5861f12b18ca4012f0c4b07252aad"&&p.primary_binding_record.bytes===107365,"Exact original binding pin");
ok(p.payload_files===406&&p.regular_files===407,"Exact genuine original inventory");
ok(eq(s.primary_intake.allowed_upload_roots,["","p196-a0-consumer25-future177-runtime-evidence/"]),"Only two declared whole-root layouts");
ok(s.primary_intake.suffix_or_basename_fallback===false&&s.primary_intake.nested_zip_extractions===0,"No permissive path or nested archive fallback");
const get=role=>JSON.parse(runtime[s.fixed_files[role].path].body);
const admission=get("admission"),projection=get("projection"),peer=get("independent_admission"),custody=get("outer_custody"),producer=get("producer_spec");
const execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"].map(k=>[k,p[k]]));
for(const [label,doc] of Object.entries({admission,projection,peer,custody}))ok(eq(doc.execution,execution),"Historical execution role "+label);
ok(admission.status==="ROOT_ADMITTED_TWO_FULL_ENDPOINTS_AFTER_GENUINE_NATIVE_AND_INDEPENDENT_REVIEW"&&eq(admission.endpoint_arguments,[13,12]),"Whole historical Root two-endpoint admission");
ok(peer.status==="INDEPENDENT_ADMITTED_A0_CONSUMER25_TWO_FULL_ENDPOINTS"&&peer.actual_checks===9605,"Whole historical independent admission");
ok(eq(admission.independent_admission,s.fixed_files.independent_admission.record)&&eq(admission.reusable_context,s.fixed_files.projection.record),"Root binds whole peer and reusable context");
ok(eq(projection.reusable_counts,{objects:40,files:81})&&Object.keys(projection.reusable_context).length===81&&Object.keys(projection.complete_original_final_epoch).length===81,"Whole accepted40/81 context and original epoch");
function pin(r){return {bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
for(const k of ["source","object"]){
 const path=t[k+"_path"];
 ok(eq(pin(projection.reusable_context[path]),t[k]),"Reusable admitted "+k);
 ok(eq(pin(projection.complete_original_final_epoch[path]),t[k]),"Full original epoch "+k);
 ok(eq(peer["selected_"+k],t[k])&&eq(admission[k==="source"?"source":"selected_object"],t[k]),"Root/peer same exact "+k);
}
ok(eq(projection.current_output_artifact,p.artifact)&&eq(peer.current_output_artifact,p.artifact)&&eq(custody.current_primary_artifact,p.artifact),"All exact output artifact authorities align");
ok(eq(custody.current_complete_binding_record,p.primary_binding_record)&&eq(peer.current_complete_binding_record,p.primary_binding_record),"All exact original binding authorities align");
ok(custody.complete_custody===true&&custody.native_raw_count===24&&custody.separate_original_count===2,"Historical complete custody and24+2");
ok(Object.keys(admission.original_native_records).length===24&&Object.keys(admission.separate_original_records).length===2,"Exact historical raw inventories retained");
ok(eq(s.producer.paths,producer.paths)&&eq(s.producer.workflow_descriptor,producer.workflow),"Literal producer paths/workflow");
const expected=Object.fromEntries(producer.source_files.map(r=>[r.path,pin(r)]));
expected[producer.workflow.controller_path]=s.producer.host;expected[producer.workflow.spec_path]=s.producer.spec;expected[producer.workflow.inactive_path]=s.producer.workflow_record;
ok(eq(expected,s.producer.source_records)&&eq(expected,custody.selected_source_records)&&Object.keys(expected).length===51,"Complete literal original51 source closure");
const producerCode=runtime[s.fixed_files.producer_source.path].body;
includes(producerCode,'new_bytes(self.out/"source"/safe_relative(relative),body',"Literal original writer source path projection");
includes(producerCode,'for role,directory in (("input",s["paths"]["inputs_directory"]),("child",s["paths"]["child_work_directory"]))',"Literal producer child-directory relocation");
includes(producerCode,'"schema":"p196-a0-consumer25-future177-runtime-complete-custody-v1"',"Original full inventory constructor");
ok(lim.parent_max_archive_bytes===2147483648&&p.artifact.bytes<lim.parent_max_archive_bytes&&lim.parent_expanded_bytes===5368709120&&lim.parent_zip_entries===4096,"Finite download and expanded-inventory bounds");
ok(lim.parent_expanded_bytes===producer.limits.collection_total_bytes,"Expanded bound matches exact original collection cap");
ok(lim.prepare_wall_seconds===1800&&lim.download_wall_seconds===600&&lim.collection_wall_seconds===120&&lim.address_space_bytes===2147483648,"Finite DATA wall/address-space limits");
const budget=s.output_budget;
ok(budget.payload_upper_bound_bytes===p.artifact.bytes+lim.nonarchive_bytes&&budget.archive_envelope_upper_bound_bytes===budget.payload_upper_bound_bytes+budget.output_binding_upper_bound_bytes+budget.zip_envelope_allowance_bytes,"Exact finite output budget arithmetic");
ok(budget.archive_envelope_upper_bound_bytes===1330651485&&budget.archive_envelope_upper_bound_bytes<lim.collection_total_bytes&&lim.collection_total_bytes===2147483648,"Output fits explicitly declared2GiB cap");
ok(lim.minimum_free_bytes_before_intake===3221225472&&lim.minimum_free_bytes_before_intake>budget.archive_envelope_upper_bound_bytes,"Finite actual free-space guard");
ok(s.raw_export.aggregate_raw_bytes===t.source.bytes+t.object.bytes+s.raw_export.receipt_max_bytes&&s.raw_export.aggregate_raw_bytes===557382,"Exact aggregate original export cap");
ok(s.raw_export.small_input_bytes===1048576&&t.object.bytes<s.raw_export.small_input_bytes&&s.raw_export.console_max_bytes===2097152,"Finite object and console bounds");
ok(Math.ceil(t.object.bytes/12288)===35&&t.object.bytes-34*12288===4192&&Math.ceil(t.object.bytes/3)*4===562648,"Exact object chunk/base64 accounting");
ok(s.native_processes===0&&s.runtime_installations===0&&s.project_object_rebuilds===0&&s.physical_inner_archive_copies===0&&s.whole_wrapper_copies===1,"No rebuild/runtime/inner copy/new native scope");
ok(s.parent.archive_body_held===false&&s.parent.primary_binding_body_held===false&&api.output.current_artifact_metadata===null,"Unheld current original bodies and future output stay unclaimed");

return {schema:"p196-a0-original5971-data-author-source-checks-v1",status:"PASS",checks,check_count:checks.length,authenticated_whole_bodies:seen.size,selected:input.selected,actual_reader_invocations:0,native_calls:0,decoder_calls:0,provider_original_requests:0,old_source_gates_reinvoked:0};
}
