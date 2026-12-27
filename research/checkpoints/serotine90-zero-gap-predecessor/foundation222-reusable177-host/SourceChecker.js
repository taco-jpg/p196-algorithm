function checkFoundation222Reusable177HostSource(input,U){
"use strict";
const checks=[];
const check=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw new Error("Source check failed: "+name);};
const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const same=(a,b)=>U.equalLosslessValues(a,b);
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const pool=input.body_pool;
check("complete source-input schema",input.schema==="p196-foundation222-reusable177-complete-source-input-v1");
for(const [key,row]of Object.entries(pool)){
 check("whole body identity "+key,same(hash(row.body),row.record)&&row.record.computed_git_blob===key);
}
const raw=role=>{const key=input.roles[role];check("complete selected role "+role,typeof key==="string"&&!!pool[key]);return pool[key].body;};
const value=role=>JSON.parse(raw(role));
const record=role=>pool[input.roles[role]].record;
const host=raw("host"),spec=value("spec"),workflow=raw("workflow"),inactive=value("inactive");
const api=value("api"),authority=value("authority_template"),native=value("native_scope");
const nativeAPI=value("native_api"),nativeAuthor=value("native_author_review");
const donor=raw("donor_host"),donorSpec=value("donor_spec"),producerAPI=value("producer_api");
const inv={...input.inverse_template,body_pool:pool};
check("complete inverse byte reproduction",same(hash(JSON.stringify(inv,null,2)+"\n"),input.inverse_record));
check("35 complete source pairs",inv.pair_count===35&&inv.pairs.length===35);
let count=0,positions=0;
for(const pair of inv.pairs){
 const start=pair.before===null?"":pool[pair.before].body;
 let current=start;
 for(const stage of pair.stages){
  check(pair.id+" exact stage input "+count,stage.before===null?current==="":same(hash(current),pool[stage.before].record));
  let after=current;
  for(const p of stage.positions){
   check(pair.id+" bounded position "+positions,Number.isSafeInteger(p.offset)&&p.offset>=0&&after.slice(p.offset,p.offset+p.before.length)===p.before);
   after=after.slice(0,p.offset)+p.after+after.slice(p.offset+p.before.length);positions++;
  }
  check(pair.id+" complete stage output "+count,after===pool[stage.after].body);
  let reverse=after;
  for(const p of [...stage.positions].reverse()){
   check(pair.id+" inverse exact replaced bytes "+count,reverse.slice(p.offset,p.offset+p.after.length)===p.after);
   reverse=reverse.slice(0,p.offset)+p.before+reverse.slice(p.offset+p.after.length);
  }
  check(pair.id+" whole stage reversal "+count,reverse===current);
  current=after;count++;
 }
 check(pair.id+" full final source",current===pool[pair.after].body);
 if(pair.kind==="LITERAL_EXISTING_BODY_COPY")check(pair.id+" literal retained body",pair.before===pair.after&&pair.stages.length===0);
}
check("31 positioned construction stages",count===31&&inv.stage_count===count&&positions===31&&inv.position_count===positions);
const runtimePairs=inv.pairs.filter(p=>p.id!=="host-api");
check("34 complete runtime rows",runtimePairs.length===34&&input.expected_runtime_files===34);
const runtimeMap=Object.fromEntries(runtimePairs.map(p=>[p.output_path,pool[p.after].record]));
check("unique runtime destination paths",Object.keys(runtimeMap).length===34);
check("30/33/34 source counts",spec.source_file_count===30&&spec.source_files.length===30&&spec.source_preflight_count===33&&spec.source_runtime_file_count===34);
check("exact supplied source rows",same(input.source_rows,spec.source_files));
for(const row of spec.source_files){
 check("runtime closure "+row.path,same(pin(row),runtimeMap[row.path]));
}
for(const [role,key]of [["host","controller_git_blob"],["spec","spec_git_blob"],["workflow","workflow_git_blob"]]){
 check("inactive selected "+role,inactive[key]===input.roles[role]);
 check("API selected "+role,same(api.selected[role],record(role)));
}
check("API inactive identity",same(api.selected.inactive,record("inactive")));
check("host exact spec pin",host.includes('SPEC_GIT = "'+input.roles.spec+'"'));
check("workflow exact host pin",workflow.includes('"'+input.roles.host+'"'));
check("workflow exact spec pin",workflow.includes('"'+input.roles.spec+'"'));
check("inactive current authority",inactive.state==="INACTIVE_SOURCE_ONLY"&&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>inactive[k]===null));
check("unbound parent source state",spec.state==="INACTIVE_SOURCE_ONLY_REUSABLE177_AUTHORITY_UNBOUND"&&spec.root_authority_source_pending===true&&spec.component_source_files_pending===false);
const futureParent=["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact","artifact_name","primary_artifact","creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","runtime_authority_record","root_custody_review_record","parent_native_adoption_record"];
for(const key of futureParent)check("future parent NULL "+key,spec.parent[key]===null);
check("future current identities NULL",Object.values(spec.future).every(x=>x===null)&&input.current_parent_observations===null&&input.current_execution===null);
check("authority template identity",same(spec.parent.runtime_authority_template_record,record("authority_template")));
check("authority template exact schema",authority.schema==="p196-root179-foundation177-reusable-compact-runtime-authority-v1");
check("authority all unobserved values NULL",authority.status===null&&Object.values(authority.execution).every(x=>x===null)&&Object.entries(authority).filter(([k])=>!["schema","status","execution","qualification"].includes(k)).every(([,v])=>v===null));
check("no prior archive holding claim",spec.parent.archive_body_held===false&&spec.parent.compact_binding_body_held===false&&spec.parent.creation_body_held===false);
check("runtime only parent authority",authority.qualification.only_runtime_and_existing_foundation_authorized===true&&authority.qualification.parent_native_admission_required===false&&authority.qualification.compact_completed_prefix_is_new_admission===false);
const func=(text,name)=>{const re=new RegExp("(^|\\n)([ ]*)def "+name+"\\([^\\n]*\\):","g"),m=re.exec(text);check("function exists "+name,!!m);const start=m.index+(m[1]?1:0),indent=m[2];const tail=text.slice(start);const next=new RegExp("\\n"+indent+"(?:def |class )","g");next.lastIndex=m[0].length;const q=next.exec(tail);return q?tail.slice(0,q.index+1):tail;};
const pre=func(host,"source_preflight"),run=func(host,"run"),load=func(host,"load_spec"),req=func(host,"require_parent");
check("unbound gate before environment and source",pre.indexOf("require_parent(spec)")<pre.indexOf('workspace = root_directory'));
check("source scope checked before token or metadata",!pre.includes("GH_TOKEN")&&!pre.includes(".current_job(")&&run.indexOf("require_parent(self.spec)")<run.indexOf('os.environ.get("GH_TOKEN"'));
check("one current job then one acquisition",run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")&&run.split("self.acquire(token)").length===2);
check("authenticate before runtime and native",run.indexOf("self.authenticate_reusable177(path)")<run.indexOf("self.materialize_runtime()")&&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
check("explicit bound parent status",req.includes('spec["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"')&&req.includes('spec["root_authority_source_pending"] is False'));
check("only genuine usable marker authorizes intake",host.includes('marker["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"')&&host.includes('marker["created"] is True and marker["usable_compact"] is True'));
check("primary observation shape explicit",req.includes('set(p["primary_artifact"]) == {"id","name","bytes","sha256"}'));
check("source activation exactly two paths",pre.includes('{w["active_path"]:"A",w["activation_path"]:"M"}')&&pre.includes('inactive_value.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,'));
check("actual bindings not filled in source packet",api.parent.all_future_observations===null&&api.output.output_metadata===null);
check("native component exact frozen pins",spec.component.controller.computed_git_blob==="50067bd6c35de6beadc3ed04a071ecc75c6b1fe6"&&spec.component.scope.computed_git_blob==="bf0975316d0cfc0959c9e832cc52e64a631d9669"&&spec.component.inactive_binding.computed_git_blob==="c71a4696ffdc502f3244fb5736539d478ae2ab1b");
for(const [name,role]of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])check("whole native selection "+name,same(spec.component[name],record(role)));
check("native API exact identity",same(spec.component.api_record,record("native_api"))&&nativeAPI.class_name==="Foundation222"&&nativeAPI.controller_file==="foundation222.py");
check("native author review exact source selection",nativeAuthor.status==="AUTHOR857_SOURCE_DATA_INVERSE_PASS_NATIVE_UNRUN"&&same(nativeAuthor.selected.controller,record("native_controller"))&&same(nativeAuthor.selected.scope,record("native_scope"))&&same(nativeAuthor.selected.inactive,record("native_inactive")));
check("native API key set literal",same(spec.component.binding_keys,nativeAPI.binding.keys)&&spec.component.binding_keys.length===23);
check("native copy30 literal",same(native.foundation_copy_contract,{schema:spec.foundation_copy_contract.schema,status:spec.foundation_copy_contract.status,required_fields:spec.foundation_copy_contract.required_fields,qualification:spec.foundation_copy_contract.qualification})&&spec.foundation_copy_contract.required_fields.length===30);
check("strict two-module scope",same(spec.component.native_counts,native.counts)&&native.counts.fresh_modules===2&&native.counts.new_full_endpoints===9&&native.counts.explicit_arguments===222&&native.counts.native_stages===6);
check("strict Foundation context sizes",native.counts.retained_parent_objects===1&&native.counts.retained_parent_context_files===2&&native.counts.initial_context_objects===1&&native.counts.initial_context_files===6&&native.counts.final_context_objects===3&&native.counts.final_context_files===8);
check("all full argument counts literal",same(native.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]]));
check("Foundation-only imports",native.targets.every(t=>same(t.imports,["P196.Foundations.LychrelDigitSums"]))&&native.infrastructure.length===0);
for(const t of native.targets)for(const k of ["source","audit"]){
 const path=spec.component.directory+"/"+t[k].path;check("literal target text "+path,same(runtimeMap[path],pin(t[k])));
}
check("native source controls unchanged",same(spec.native_limits,native.limits)&&same(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0})&&same(spec.native_prior_debits,native.prior_native_costs));
check("exact CPU memory audit flags",spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.one_cpu===true&&spec.native_limits.threads===1&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.cleanup_wall_seconds===3&&spec.native_limits.default_stack_unchanged===true);
check("Foundation source/object literal",spec.foundation.source_record.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&spec.foundation.object_record.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&same(spec.foundation.context,native.foundation_context));
check("same exact R95 inventory",same(spec.runtime,native.runtime)&&same(spec.runtime,donorSpec.runtime)&&same(spec.runtime_archive_record,pin(native.exact_runtime_zip_record))&&spec.runtime.regular_file_count===4672);
check("parent producer exact full body",same(spec.producer.host,record("donor_host"))&&same(spec.producer.spec,record("donor_spec"))&&same(spec.producer.workflow_record,record("donor_workflow")));
check("parent compact policy exact",same(spec.producer.compact,donorSpec.reusable_compact));
check("parent workflow metadata separate from workflow byte record",same(spec.producer.workflow,donorSpec.workflow)&&same(spec.producer.source_records[donorSpec.workflow.inactive_path],record("donor_workflow")));
const parentSource=Object.fromEntries(donorSpec.source_files.map(r=>[r.path,pin(r)]));
parentSource[donorSpec.workflow.controller_path]=record("donor_host");parentSource[donorSpec.workflow.spec_path]=record("donor_spec");parentSource[donorSpec.workflow.inactive_path]=record("donor_workflow");
check("exact47 parent source inventory",Object.keys(parentSource).length===47&&same(parentSource,spec.producer.source_records));
check("parent source snapshot projection exact",host.includes('member = "source/"+relative.replace("/","__")')&&donor.includes('member = "source/"+path.replace("/","__")'));
check("complete compact wrapper policy",spec.compact_intake.wrapper_regular_files===2&&same(spec.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"])&&spec.compact_intake.inner_archive_virtual===true&&spec.compact_intake.physical_inner_archive_copies===0);
check("exact two allowed upload roots",same(spec.compact_intake.allowed_upload_roots,["","p196-foundation177-relaxed-witness-reusable-output/"]));
const auth=func(host,"authenticate_reusable177"),val=func(host,"validate_compact_originals"),wrap=func(host,"wrapper_members");
check("strict wrapper member bijection",wrap.includes('if set(physical) != names:')&&wrap.includes('require(len(candidates) == 1')&&wrap.includes('"logical_to_physical":{name:info.filename'));
check("bounded authenticated virtual ZIP",auth.includes('self.inner_archive_record = self.stream_member(')&&auth.includes('view = h.TimedSeekReader(inner_stream,p["inner_archive_record"]["bytes"],self.remaining)')&&!auth.includes("inner_stream.read()"));
check("complete compact regular member bijection",auth.includes('set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name}'));
check("all compact leaves streamed",auth.includes('for name,record in sorted(files.items()):')&&auth.includes('actual = self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)'));
check("no recursive compact extraction",!host.includes(".extractall(")&&!auth.includes(".extract(")&&!auth.includes('new_bytes(self.out/"original"'));
check("exact compact Foundation and runtime selection",auth.includes('expected_record(files[prod["current_runtime_member"]],self.spec["runtime_archive_record"]')&&auth.includes('expected_record(files[member],projected(record),"Exact Foundation compact member")'));
check("all payload bytes before native-ready flag",auth.indexOf("self.validate_compact_originals(binding,creation,files)")<auth.indexOf("self.current_parent_authenticated = True"));
check("whole wrapper rehash after complete nested verification",auth.includes('expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),'));
check("Root marker joined to complete creation original",auth.includes('creation[key] == marker[key]')&&auth.includes('self.bounded_json(outer,members[cfg["creation_file"]]'));
check("creation-only rejected",spec.compact_intake.creation_only_allowed_for_intake===false&&spec.compact_intake.failed_or_omitted_creation_allowed_for_intake===false&&auth.includes('creation["created"] is creation["usable_compact"] is True'));
check("historical primary is provenance only",auth.includes('"historical_full_archive_bodies_reauthenticated":False')&&val.includes('"Compact custody cannot imply new mathematical or historical-archive authentication"'));
check("compact source and parent job identity joined",val.includes('source["source_records"] == prod["source_records"]')&&val.includes('job["id"] == p["job_id"]')&&val.includes('job["head_sha"] == p["source_commit"]'));
check("parent terminal failure permitted without new admission",req.includes('p["terminal_conclusion"] in ("success","failure")')&&spec.parent.native_acceptance_required===false&&spec.producer.parent_target_objects_installed===0);
check("original creation resource observations authenticated",val.includes('creation["projected_zip_envelope_bytes"] == envelope')&&val.includes('creation["observed_free_bytes_before"] >= creation["required_free_bytes"]'));
const keys=t=>new Set([...t.matchAll(/["']([A-Za-z][A-Za-z0-9_]*)["']\s*:/g)].map(m=>m[1]));
const readkeys=(t,obj)=>new Set([...t.matchAll(new RegExp("\\b"+obj+'\\["([A-Za-z][A-Za-z0-9_]*)"\\]',"g"))].map(m=>m[1]));
const cut=(text,a,b)=>{const start=text.indexOf(a),end=text.indexOf(b,start);check("whole constructor delimiters "+a,start>=0&&end>start);return text.slice(start,end);};
const creationKeys=keys(cut(donor,"    report = {\n        \"schema\":cfg[\"creation_schema\"]","    writing_started = False"));
const compactKeys=keys(cut(donor,"        compact_binding = {","        compact_raw = h.json_bytes(compact_binding)"));
const primaryKeys=keys(cut(func(donor,"collect"),"    result = {","    record = new_json(out/spec[\"paths\"][\"binding\"]"));
for(const key of readkeys(auth+val,"creation"))check("literal creation writer key "+key,creationKeys.has(key));
for(const key of readkeys(val,"binding"))check("literal compact writer key "+key,compactKeys.has(key));
for(const key of readkeys(val,"primary"))check("literal primary writer key "+key,primaryKeys.has(key));
const copyBlock=cut(host,"        copy = {","        require(set(copy)");
const copyKeys=keys(copyBlock);for(const key of ["source_commit","base_commit","run_id","attempt"])copyKeys.add(key);
check("current copy constructor exact30",same([...copyKeys].sort(),[...spec.foundation_copy_contract.required_fields].sort()));
const bindingBlock=cut(host,"        binding = {","        require(set(binding)");
check("current binding constructor exact23",same([...keys(bindingBlock)].sort(),[...spec.component.binding_keys].sort()));
check("current carrier is physical wrapper",bindingBlock.includes('"whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"])')&&copyBlock.includes('"current_carrier_record":native_pin(self.archive_record)'));
check("historical compact only a provenance record",copyBlock.includes('"historical_compact_record":native_pin(self.spec["foundation"]["historical_compact_record"])')&&copyBlock.includes('"historical_archive_extractions":0'));
const prepare=func(host,"prepare_direct_inputs");
check("direct input exactly three files",prepare.includes('len(seen) == 3')&&prepare.includes('os.rename(staging,self.inputs)'));
check("no accepted target installation",prepare.includes('for name,expected in self.spec["foundation"]["context"].items()')&&!prepare.includes('scope["targets"]'));
const exec=func(host,"execute_component");
check("literal native class API",exec.includes('gate = self.component.Foundation222(self.scope,self.scope_raw,binding,raw)')&&exec.includes("gate.run()")&&exec.includes("gate.close_receipt(failure)"));
check("zero preinstalled project objects",exec.includes('gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}'));
check("all current custody protected",exec.includes('self.out/self.spec["paths"]["current_compact_binding"]:self.compact_binding_record')&&exec.includes('self.out/self.spec["paths"]["current_creation"]:self.creation_record'));
check("native six-stage49 requirement",exec.includes("range(1,7)")&&exec.includes("len(expected_raw) == 49")&&exec.includes("not gate.raw_exporter.missing_members")&&exec.includes("not gate.export_errors"));
check("exact49 native member recipe",nativeAPI.output.success_raw_count===49&&nativeAPI.output.native_raw_members.length===49&&new Set(nativeAPI.output.native_raw_members).size===49);
check("two separate current original names",same(spec.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"])&&api.separate_originals===2&&api.native_originals===49);
const exporter=func(host,"export_original_component_binding");
check("new exact binding protocol",spec.host_binding_export.prefix==="FOUNDATION222_HOST_BINDING"&&spec.host_binding_export.first_transfer_id===9900000000&&exporter.includes('cfg["prefix"] == "FOUNDATION222_HOST_BINDING"')&&exporter.includes('cfg["first_transfer_id"] == 9900000000'));
check("new exact export schema",exporter.includes('cfg["schema"] == "p196-foundation222-host-original-binding-copy-export-v1"'));
check("unchanged bounded export caps",spec.host_binding_export.chunk_raw_bytes===12288&&spec.host_binding_export.chunk_base64_bytes===16384&&spec.host_binding_export.per_file_bytes===1048576&&spec.host_binding_export.total_original_bytes===2097152&&spec.host_binding_export.console_bytes===4194304&&spec.host_binding_export.wall_seconds===20);
check("only present original bytes exported",exporter.includes('missing.append(member)')&&exporter.includes('emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})')&&exporter.includes('"native_raw_members_added": 0'));
let normalized=exporter.replace("literal49 native originals","literal121 native originals").replace("p196-foundation222-host-original-binding-copy-export-v1","p196-foundation177-relaxed-witness-host-original-binding-copy-export-v1").replace("FOUNDATION222_HOST_BINDING","FOUNDATION177_HOST_BINDING").replace("9900000000","9800000000");
check("binding exporter logic inherited literally",normalized===func(donor,"export_original_component_binding"));
const transportPath=spec.transport.path,runtimePath=spec.runtime_helper.path;
check("current helper source path metadata",transportPath===spec.workflow.packet_directory+"/helpers/custody_transport.py"&&runtimePath===spec.workflow.packet_directory+"/helpers/exact_r95.py"&&same(runtimeMap[transportPath],spec.transport.record)&&same(runtimeMap[runtimePath],spec.runtime_helper.record));
check("frozen transport record",Object.values(runtimeMap).some(r=>r.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"));
check("frozen runtime helper record",Object.values(runtimeMap).some(r=>r.computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"));
check("runtime bootstrap exact adapter contract",host.includes('adapter = object.__new__(r95.RuntimeBootstrap)')&&host.includes('adapter.counts = {"runtime_archive_endpoint_request_attempts":0}')&&host.includes('inventory = adapter.extract_runtime(runtime_path)'));
check("runtime manifest-derived space guard",host.includes('expanded_bytes = sum(x["bytes"] for x in regular)')&&host.includes('observed_free >= required_free')&&host.includes('"current_output_bytes_predicted":False'));
const retirement=func(host,"retire_verified_runtime_scratch");
check("retirement only after immutable native close",retirement.includes('if host.get("component_closed") is not True:')&&retirement.includes('host["component_started"] is True')&&retirement.includes("observed == leaves|extra"));
check("retained runtime before and after retirement",retirement.includes('"Retained exact R95 before scratch retirement"')&&retirement.includes('"Retained original R95 after scratch retirement"'));
check("no whole wrapper retirement",retirement.includes('"whole_current_compact_removed":False')&&!retirement.includes('unlink(spec["paths"]["archive"])'));
check("primary-only workflow five steps",(workflow.match(/      - name:/g)||[]).length===5&&!workflow.includes("compact_upload")&&!workflow.includes("continue-on-error"));
check("whole evidence upload always",workflow.includes("id: primary\n        if: always()")&&workflow.includes("compression-level: 0")&&workflow.includes(safeName(spec.paths.output_directory))&&workflow.includes(safeName(spec.paths.child_work_directory)));
function safeName(x){return x;}
check("finite wrapper and primary ceilings",spec.limits.parent_max_archive_bytes===2149580800&&spec.limits.parent_expanded_bytes===2148532224&&spec.limits.collection_total_bytes===6442450944);
check("output planning arithmetic",spec.output_budget.predicted_upper_bound===5665512492&&spec.output_budget.predicted_upper_bound<spec.limits.collection_total_bytes);
check("all source-only operations zero",Object.values(input.operations).every(x=>x===0));
const note=value("boundedProducerNote");
check("bounded producer review scope retained",note.status==="NO_CONCRETE_MISMATCH_FOUND_IN_TWO_REQUESTED_METHODS"&&same(note.read_methods,["authenticate_reusable177","validate_compact_originals"])&&note.operations.full_source_gate_invocations===0);
for(const method of note.read_methods)check("bounded-reviewed method unchanged "+method,func(host,method)===func(pool[note.selected_draft_host.computed_git_blob].body,method));
const history=value("construction_history");
check("first source draft and corrections preserved",history.source_corrections.length===3&&history.source_corrections[0].spans.length===5&&history.api_builder.attempts[0].status==="PARSE_ERROR_BEFORE_EXECUTION"&&history.api_builder.attempts[1].status==="COMPLETE_API_CREATED");
const peer=value("nativeControlsPeerIndex");
check("first source-gate failure preserved",value("first_source_check_error").status==="SOURCE_CHECK_FAILED"&&history.source_corrections[2].renames.length===19);
check("prior native actual source peer reused",peer.status==="PASS_INDEPENDENT1701_SOURCE_ONLY_NO_SELECTED_CORRECTION");
return {schema:"p196-foundation222-reusable177-author-source-checks-v1",
 status:"PASS_SOURCE_ONLY_INACTIVE_COMPACT_PARENT_UNBOUND",
 selected:{host:record("host"),spec:record("spec"),workflow:record("workflow"),inactive:record("inactive"),api:record("api")},
 count:checks.length,checks,
 native:{modules:2,full_endpoints:9,explicit_arguments:222,stages:6,originals:49,separate_originals:2,context:[[1,2],[1,6],[3,8]],prior:{attempts:0,wall_seconds:0,cpu_seconds:0}},
 inverse:{pairs:35,stages:31,positions:31,record:input.inverse_record},
 current_parent:null,current_execution:null,current_native_acceptance:null,
 syntax_qualification:"Whole Python source is preserved and inspected as source text. No Python execution or AST/runtime invocation was performed; the future preflight performs its literal AST checks.",
 operations:{source_checker_invocations:1,old_gate_invocations:0,python_execution:0,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_original_requests:0,archive_requests:0,ref_mutations:0}};
}
