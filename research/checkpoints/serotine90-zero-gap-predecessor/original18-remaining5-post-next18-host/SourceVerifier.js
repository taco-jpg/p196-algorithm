function verifyRemainingFivePrimary349Source(input,U){
  "use strict";
  const checks=[];
  function ok(value,name){if(!value)throw Error(name);checks.push(name);}
  const J=x=>JSON.stringify(x);
  const eq=(a,b)=>J(a)===J(b);
  const ident=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
  const pool=input.inverse.source_pool;
  const body=pin=>{if(!pool[pin])throw Error("Missing literal "+pin);return pool[pin].body;};
  const selected=input.selected;
  const H=body(selected.host.record.computed_git_blob),S=JSON.parse(body(selected.spec.record.computed_git_blob));
  const C=body(selected.selector.record.computed_git_blob),W=body(selected.workflow.record.computed_git_blob);
  const A=JSON.parse(body(selected.activation.record.computed_git_blob));
  const old=input.baseline.selected,OH=body(old.host.record.computed_git_blob);
  const OS=JSON.parse(body(old.spec.record.computed_git_blob)),OC=body(old.selector.record.computed_git_blob);
  const P=JSON.parse(input.producer.files.spec.raw),PH=input.producer.files.host.raw,PC=input.producer.files.selector.raw;
  function has(text,part,label){ok(text.includes(part),label);}
  function block(text,start,end){const a=text.indexOf(start),b=text.indexOf(end,a+start.length);if(a<0||b<a)throw Error("Missing block "+start);return text.slice(a,b);}
  function apply(text,positions,reverse){
    const rows=reverse?positions.map((p,i)=>({offset_utf16:p.offset_utf16+positions.slice(0,i).reduce((n,v)=>n+v.after.length-v.before.length,0),before:p.after,after:p.before})):positions;
    let finish=0;
    for(const p of rows){if(!Number.isSafeInteger(p.offset_utf16)||p.offset_utf16<finish||text.slice(p.offset_utf16,p.offset_utf16+p.before.length)!==p.before)throw Error("Exact positioned inverse");finish=p.offset_utf16+p.before.length;}
    for(const p of rows.slice().reverse())text=text.slice(0,p.offset_utf16)+p.after+text.slice(p.offset_utf16+p.before.length);
    return text;
  }
  ok(input.schema==="p196-remaining5-actual349-primary-focused-source-input-v1","source-only input schema");
  ok(input.status==="ACTUAL349_PRIMARY_BOUND_CURRENT_EXECUTION_UNBOUND","unbound source qualification");
  for(const [pin,row] of Object.entries(pool))ok(eq(ident(row.body),row.record)&&row.record.computed_git_blob===pin,"whole source identity "+pin);
  let stages=0,positions=0;
  for(const pair of input.inverse.pairs){
    let text=body(pair.before_ref);
    for(const stage of pair.stages){
      ok(eq(ident(text),stage.before_record),"before "+pair.key+"/"+stages);
      text=apply(text,stage.positions,false);
      ok(eq(ident(text),stage.after_record),"after "+pair.key+"/"+stages);
      stages++;positions+=stage.positions.length;
    }
    ok(text===body(pair.after_ref),"whole forward "+pair.key);
    for(const stage of pair.stages.slice().reverse())text=apply(text,stage.positions,true);
    ok(text===body(pair.before_ref),"whole inverse "+pair.key);
  }
  ok(input.inverse.pair_count===15&&input.inverse.changed_pairs===5&&input.inverse.unchanged_pairs===10,"exact fifteen pairs");
  ok(stages===input.inverse.stage_count&&positions===input.inverse.position_count,"complete positioned stage counts");
  for(const [name,row] of Object.entries(selected))ok(row.record.computed_git_blob===ident(body(row.record.computed_git_blob)).computed_git_blob&&row.path===S.workflow[{host:"controller_path",spec:"spec_path",selector:"companion_path",workflow:"inactive_path",activation:"activation_path"}[name]],"selected path "+name);
  for(const [name,row] of Object.entries(input.producer.files))ok(eq(ident(row.raw),row.record),"literal next18 producer "+name);
  ok(input.producer.index==="6930774bcab19ae41f282903dfebb2c3209a51e9"&&input.producer.peer==="0ef659f21ce811881587e26938df77b9db41975f","sealed exact next18 source/peer");
  ok(S.producer_reference.host.computed_git_blob==="afb0b6254f534a9f9161515a27b141c6a74e9e94"&&S.producer_reference.selector.computed_git_blob==="bed4bf3f8f0be7bbd2b4dd6beec5eb9ff7da5e91","frozen outer producer identities");
  ok(eq(S.producer_reference.workflow,P.workflow)&&eq(S.producer_reference.source_files,P.source_files)&&eq(S.producer_reference.parent_review_files,P.parent_review_files),"all next18 producer paths/inputs");
  ok(S.producer_reference.source_record_count===18&&P.source_files.length+P.parent_review_files.length+4===18,"eighteen prior source records");
  ok(eq(S.producer_reference.parent,P.parent)&&eq(S.producer_reference.accepted_a0,P.accepted_a0)&&eq(S.producer_reference.component,P.component),"literal past A0/component metadata");
  ok(S.source_files.length===50&&input.component_runtime_inputs.length===49,"fifty inputs and unchanged forty-nine component files");
  ok(eq(S.source_files.filter(x=>x.computed_git_blob!==S.transport.computed_git_blob),input.component_runtime_inputs),"unchanged full component runtime map");
  ok(S.transport.computed_git_blob===OS.transport.computed_git_blob&&S.transport.path===S.workflow.packet_directory+"/helpers/custody_transport.py","unchanged local transport copy");
  const normalizedCounts={...S.counts,compact_archive_endpoint_requests:S.counts.current_primary_archive_endpoint_requests,compact_storage_transfers:S.counts.current_primary_storage_transfers};
  delete normalizedCounts.current_primary_archive_endpoint_requests;delete normalizedCounts.current_primary_storage_transfers;
  ok(eq(S.component,OS.component)&&eq(Object.fromEntries(Object.keys(OS.counts).map(k=>[k,normalizedCounts[k]])),OS.counts)&&Object.keys(normalizedCounts).length===Object.keys(OS.counts).length&&eq(S.native_limits,OS.native_limits)&&eq(S.preparation_limits,OS.preparation_limits),"component counts/finite native limits literal; explicit current-primary labels");
  ok(eq(S.strict_input_selection,OS.strict_input_selection)&&eq(S.accepted340_carriage,OS.accepted340_carriage),"accepted340 and strict context restoration literal");
  ok(S.counts.new_source_compiles===5&&S.counts.new_full_endpoints===7&&S.counts.explicit_arguments===96&&S.counts.native_stages===15,"exact remaining5 native scope");
  ok(S.counts.base_objects===25&&S.counts.base_context_files===60&&S.counts.parent_objects===29&&S.counts.parent_context_files===74&&S.counts.initial_context_files===84&&S.counts.final_objects===34&&S.counts.final_context_files===89,"strict restoration counts");
  ok(eq(S.component.prior_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202})&&eq(S.component.prior_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"prior221/202 and unchanged cumulative1200");
  const RA=input.actual349.root_admission,PA=input.actual349.independent_review;
  ok(eq(ident(RA.raw),RA.record)&&RA.record.computed_git_blob==="3d16ce659a013504553e4b594dd2531a136f3ecd","whole genuine Root349 final admission");
  ok(eq(ident(PA.raw),PA.record)&&PA.record.computed_git_blob==="af055d51611849b9d1dc484f0ca585973eaf4b85","whole genuine independent349 review");
  const rd=JSON.parse(RA.raw),pd=JSON.parse(PA.raw);
  ok(rd.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&pd.status==="PASS_INDEPENDENT_CURRENT_NEXT18_NATIVE_RESULT","actual original349 is separately Root/peer admitted");
  ok(S.parent.root_custody_review===RA.record.computed_git_blob&&S.parent.root_native_admission===RA.record.computed_git_blob&&S.parent.independent_native_review===PA.record.computed_git_blob,"Root349 custody and native pointers bound exactly");
  ok(eq(S.actual_parent_admission.root_record,RA.record)&&eq(S.actual_parent_admission.independent_record,PA.record)&&S.actual_parent_admission.rerun_native_suites===0&&S.actual_parent_admission.objects_installed_into_remaining5===0,"known admitted next18 objects preserved only");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])ok(S.parent[k]===rd.execution[k]&&S.parent[k]===pd.execution[k],"actual native Root/peer execution "+k);
  const ar=rd.artifact_metadata.artifacts[0];
  ok(rd.artifact_metadata.total_count===1&&rd.artifact_metadata.artifacts.length===1&&ar.id===S.parent.artifact.id&&ar.size_in_bytes===S.parent.artifact.bytes&&ar.digest==="sha256:"+S.parent.artifact.sha256,"sole actual primary descriptor");
  ok(eq(rd.primary_binding_record,S.parent.primary_binding_record)&&rd.primary_inventory_files===951&&rd.optional_companion_upload.artifact===null,"complete primary and no fabricated companion");
  ok(rd.optional_companion_upload.status==="FAILED_ARGUMENT_LIST_TOO_LONG_NO_ARTIFACT"&&rd.optional_companion_upload.body_in_primary===false,"original missing post-upload manifest qualification");

  ok(Object.values(S.future).every(x=>x===null)&&S.skeleton.actual_parent_authority_bound===true,"current execution remains NULL; genuine past custody authority is bound");
  ok(S.parent.artifact.id===17964920078&&S.parent.artifact.bytes===2178043270&&S.parent.artifact.sha256==="dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48","one exact observed current primary");
  ok(S.parent.regular_files===952&&S.parent.primary_payload_files===951,"951 original payloads plus binding");
  ok(S.parent.archive_role==="ORIGINAL_NEXT18_PRIMARY_FROZEN_BEFORE_OPTIONAL_SELECTOR"&&S.parent.original_optional_companion.artifact_id===null&&S.parent.original_optional_companion.manifest_body_in_current_primary===false,"no nonexistent companion or after-primary manifest");
  ok(!("manifest_record" in S.parent)&&!("manifest_member" in S.parent)&&!("primary_artifact" in S.parent),"no companion-specific primary aliases");
  const L=input.actual349.whole_saved_log,BR=input.actual349.root_original_binding;
  ok(eq(ident(L.raw),L.record)&&L.record.computed_git_blob==="36017d5b064a509315c084146bb3dc5fb4a08a33","whole genuine saved349 log identity");
  ok(eq(ident(BR.raw),BR.record)&&BR.record.computed_git_blob==="397cbc96a03151b974c7185cdaebf9a89742b976","whole original349 root-binding identity");
  const binding=U.parseLosslessJSON(BR.raw).value;
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])ok(binding[k]===S.parent[k],"literal actual349 execution "+k);
  function tag(name){const lines=L.raw.split("\n").filter(x=>x.includes(" "+name+" "));if(lines.length!==1)throw Error("Original log tag "+name);return JSON.parse(lines[0].slice(lines[0].indexOf(" "+name+" ")+name.length+2));}
  const custody=tag("A0_NEXT18_CORE14_CUSTODY"),selection=tag("A0_NEXT18_COMPACT");
  ok(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===951&&custody.custody_errors===0&&custody.unverified_files===0&&custody.fallback_upload_paths.length===0,"actual collector complete951 reported");
  ok(eq(custody.binding_record,S.parent.primary_binding_record)&&custody.whole_accepted_a0_verified===true&&custody.retained_compact320_verified===true,"exact actual current binding and carried A0/compact flags");
  ok(selection.primary_artifact_id===S.parent.artifact.id&&selection.primary_archive_sha256===S.parent.artifact.sha256&&selection.selected_existing_files===700&&selection.selected_existing_bytes===800882518,"original selector summary is known evidence, not an uploaded artifact");
  ok(eq(selection.manifest_record,S.parent.original_optional_companion.manifest_record)&&L.raw.includes("Argument list too long")&&L.raw.includes("The least common ancestor is /home/runner/work/_temp"),"genuine failed optional upload and exact primary root");
  ok(S.outer_custody.original_post_upload_manifest_not_in_primary===true&&S.outer_custody.original_execution_binding_record.computed_git_blob===BR.record.computed_git_blob,"explicit absent-manifest and execution provenance");
  ok(S.forbidden_artifact_ids.includes(17962474776)&&S.forbidden_artifact_ids.includes(17962717767)&&S.forbidden_artifact_ids.includes(17951617177),"old A0 and historical compact endpoints forbidden");
  ok(S.retained_a0.artifact.id===17962474776&&S.retained_a0.manifest_record.computed_git_blob==="3efb72a14c10592363840d09ac575d86c9420846"&&S.retained_a0.primary_binding_record.computed_git_blob==="eb888087414d4248b3b0547a1bab83bc8df254ec","genuine old A0 bytes pinned");
  ok(S.retained_a0.source_commit===P.parent.source_commit&&S.retained_a0.run_id===P.parent.run_id&&S.retained_a0.observed_host_status===P.parent.observed_host_status,"genuine A0 historical execution unchanged");
  ok(eq(S.retained_a0_producer_reference,OS.producer_reference)&&eq(S.retained_a0_native_contract,OS.parent_native_contract),"literal inner A0 schema and producer references");
  ok(S.retained_a0_admission.root.computed_git_blob==="fadc67ff39eb2a3606042ccac0bada16bc758782"&&S.retained_a0_admission.peer.computed_git_blob==="d2092bd6af3abac0dc6fa24d55b34afdcf091454","actual past A0 Root and peer provenance");
  ok(S.parent.excluded_post_upload_manifest===P.paths.companion_directory+"/selection.json"&&S.parent.output_prefix===P.paths.output_directory+"/"&&S.parent.parent_snapshot_prefix===P.paths.parent_snapshot+"/","exact primary root, inner snapshot and absent after-primary manifest paths");
  ok(S.parent.expected_manifest_schema===P.companion.schema&&S.parent.expected_primary_schema==="p196-a0-next18-future-core14-complete-custody-v1","literal next18 selector/collector schemas");
  ok(S.parent_native_contract.attempt_schema==="p196-a0-next18-attempt-v1"&&S.parent_native_contract.acceptance_schema==="p196-a0-next18-scoped-acceptance-v1","literal next18 component receipt schemas");
  has(PH,'"schema": "p196-a0-next18-future-core14-host-result-v1"',"producer host result schema");
  has(PC,'"schema": "p196-a0-next18-future-core14-compact-companion-v1"',"producer companion schema");
  has(H,'and spec["skeleton"]["actual_parent_authority_bound"] is True',"pre-intake future authority guard");
  has(H,'and art["id"] not in spec["forbidden_artifact_ids"]',"forbidden old endpoint guard");
  has(H,'self.authenticate_post_next18(path)\n        self.execute_component()',"new custody gate precedes unchanged component");
  ok(!H.includes("def authenticate_future_a0("),"old A0 entry cannot be relabelled");
  const outer=block(H,"    def authenticate_post_next18(","    def validate_retained_a0_snapshot(");
  const inner=block(H,"    def validate_retained_a0_snapshot(","    def actual_component_binding(");
  has(outer,'self.archive_record["sha256"] == p["artifact"]["sha256"]',"whole new companion hash prerequisite");
  has(outer,'set(members) == {prefix+name for name in original_files} | {binding_name}',"whole primary binding/member bijection");
  has(outer,'and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}',"complete original next18 custody only");
  has(outer,'rows = {prefix+name:original_files[name] for name in selected}',"exact full binding-derived selected meaningful members");
  has(outer,'{name for name in original_files if name.startswith(parent_prefix)} == set(expected_parent)',"complete parentA0 exact set");
  has(outer,'expected_record(original_files[name],record,"exact retained parentA0 "+name)',"every parentA0 snapshot record joined to genuine old manifest");
  has(outer,'expected_record(inner_manifest["files"][inner_compact],compact_record',"single separate compact320 identity");
  has(outer,'for relative in sorted(original_files):',"all primary payloads visited");
  has(outer,'self.stream_member(archive,members[name],original_files[relative],destination)',"every primary payload full identity rehashed");
  has(outer,'destination = None',"unselected recursive/expanded payloads do not create disk copies");
  has(outer,'p["excluded_post_upload_manifest"] not in members',"no fabricated old selector manifest");
  has(outer,'expanded_bytes == sum(info.file_size for info in members.values())',"whole ZIP expanded totals joined");
  has(outer,'sum(record["bytes"] for record in rows.values()) <= lim["materialized_parent_selected_bytes"]',"bounded meaningful snapshot");
  has(outer,'"post_upload_manifest_was_not_in_primary":True,"post_upload_manifest_synthesized":False',"new receipt explicitly qualifies missing original");
  const transport=body(S.transport.computed_git_blob);
  has(transport,'def stream_member(self, archive, info, expected, destination=None):',"inherited hash-only stream interface exists");
  has(transport,'if destination is not None:',"inherited stream writes only selected outputs");
  has(transport,'expected_record(rec, projected(expected), info.filename)',"all inherited streamed identities require bytes/SHA/Git");

  ok(!inner.includes("zipfile")&&!inner.includes("self.archive_record")&&!inner.includes("self.acquire("),"inner selected-byte validation never claims or fetches old ZIP");
  has(inner,'member_records[compact_name] = compact_record',"exact old logical member map with one carried compact");
  has(inner,'sum(v["bytes"] for v in member_records.values()) == p["total_uncompressed_bytes"]',"complete historical selected-byte count");
  has(inner,'"historical_A0_archive_live_hash_claimed":False,"historical_A0_archive_reconstructed":False',"truthful historical ZIP qualification");
  has(inner,'original_files[member],record,"unchanged original340 current "+name',"every original340 current member retained");
  has(inner,'self.accepted340_record = file_record(object_path,history["object"]["bytes"],tick=self.remaining)',"live exact accepted340 object hash");
  has(outer,'inner_snapshot = snapshot/safe_relative(prefix+parent_prefix.rstrip("/"))',"fixed two-level snapshot resolution");
  has(outer,'retained = self.validate_retained_a0_snapshot(inner_snapshot,retained_records,compact_record)',"historical A0 semantic validation before component");
  has(outer,'"A0_objects_installed":0,"next18_objects_installed":0',"neither current parent object installed");
  has(outer,'len(producer_rows) == ref["source_record_count"] == 18',"exact eighteen producer records");
  has(outer,'validation["original_input_records"] == ref["parent_validation_input_records"]',"all37 accepted-A0 producer receipt joins");
  ok(Object.keys(S.producer_reference.parent_validation_input_records).length===37,"full37 known past input identity map");
  const expectedInputs=Object.fromEntries(Object.entries(P.accepted_a0.evidence_members).map(([k,v])=>[k,v.record]));
  for(const [k,v] of Object.entries(expectedInputs))ok(eq(S.producer_reference.parent_validation_input_records[k],v),"literal original A0 input "+k);
  has(outer,'result["status"] == contract["failure_status"] and result["failure"] is not None',"genuine future failure remains failure");
  has(outer,'attempt is not None and acceptance is not None',"future reported success needs its originals");
  has(outer,'HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NEXT18_REVIEW',"no source-only parent acceptance claim");
  for(const [start,end] of [
      ["def verified_module(","h = verified_module("],
      ["def complete_record(","def require_future_parent_ready("],
      ["def validate_remaining5_input_contract(","def source_preflight("],
      ["def export_original_component_bindings(","def collect("]]){
    ok(block(H,start,end)===block(OH,start,end),"literal unchanged function "+start);
  }
  ok(block(H,"    def actual_component_binding(","    def execute_component(")===block(OH,"    def actual_component_binding(","    def execute_component(").replaceAll("future_a0","post_next18"),"native binding unchanged except authenticated outer flag");
  ok(block(H,"    def execute_component(","    def run(")===block(OH,"    def execute_component(","    def run(").replaceAll("future-a0","post-next18"),"native engine preparation/run literal except outer failure schema");
  ok(eq(S.host_binding_export,OS.host_binding_export),"same two original bindings export");
  ok(S.output_raw_contract.native_success_raw_files===106&&S.output_raw_contract.external_host_binding_files===2&&S.host_binding_export.first_transfer_id===8500000000,"unchanged106+2 raw contract");
  has(C,'parent_prefix+spec["parent"]["output_prefix"]+spec["parent"]["parent_snapshot_prefix"]',"accepted340 new two-level snapshot selection");
  has(C,'+spec["retained_a0"]["output_prefix"]+history["context_object"]',"exact deepest accepted340 object path");
  has(C,'{name for name in files if name.startswith(parent_prefix)} == set(expected_parent)',"optional companion preserves whole current snapshot");
  has(C,'spec["paths"]["archive"] not in selected_names',"companion excludes recursive whole current carrier");
  has(C,'MAX_SELECTED_BYTES = 1610612736',"unchanged companion1.5GiB");
  has(C,'MAX_FILES = 1024',"unchanged companion1024files");
  has(C,'OMITTED_NO_PARTIAL_COMPANION_SELECTION',"whole companion omission on limit");
  has(C,'historical_A0_archive_live_hash_claimed',"companion retains separate historical receipt qualification");
  const normalizedLimits={...S.limits,parent_max_archive_bytes:OS.limits.parent_max_archive_bytes};
  delete normalizedLimits.parent_expanded_bytes;delete normalizedLimits.materialized_parent_selected_bytes;
  ok(eq(normalizedLimits,OS.limits)&&S.limits.parent_max_archive_bytes===3221225472&&S.limits.parent_expanded_bytes===3221225472&&S.limits.materialized_parent_selected_bytes===1610612736,"only explicit primary3GiB and selected1.5GiB outer byte bounds added");
  has(C,'upload_relative = [out.name+"/"+prefix.rstrip("/")',"small exact whole-directory upload roots");
  has(C,'matched == set(physical) and len(matched) == len(selected)+1',"upload root matched set equals every selected file");
  has(C,'no_per_file_action_argument_list',"manifest explains bounded action input");
  has(C,'"paths":"\\n".join(upload_paths)',"action receives root list rather than all member paths");
  ok(S.companion.maximum_upload_path_bytes===4096&&S.companion.maximum_upload_roots===9,"at most9 roots and4096 path bytes");
  has(C,'len(upload_relative) == len(set(upload_relative)) <= spec["companion"]["maximum_upload_roots"] == 9',"upload roots explicitly bounded");
  has(C,'if root.is_dir():',"directory root enumeration is complete");
  has(C,'not child.is_symlink()',"hidden/redirected upload members handled safely");

  has(W,"include-hidden-files: true","hidden source preservation");
  ok((W.match(/include-hidden-files: true/g)||[]).length===2,"both full and compact preserve hidden files");
  has(W,'timeout-minutes: 60',"unchanged job wall");
  has(W,'ulimit -v 8388608',"unchanged8GiB");
  has(W,S.workflow.active_path,"own workflow trigger");
  ok(W.includes("branches:\n      - "+S.branch)&&W.includes("paths:\n      - "+S.workflow.active_path),"isolated branch+own path trigger");
  ok(!W.includes("serotine90-original18-remaining5-future-a0.yml"),"no old workflow trigger");
  for(const k of ["host","spec","selector"])has(W,selected[k].record.computed_git_blob,"workflow exact pin "+k);
  ok(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.parent_artifact_id===17964920078&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"inactive actual activation authorities");
  ok(A.controller_git_blob===selected.host.record.computed_git_blob&&A.spec_git_blob===selected.spec.record.computed_git_blob&&A.selector_git_blob===selected.selector.record.computed_git_blob&&A.workflow_git_blob===selected.workflow.record.computed_git_blob,"all activation pins exact");
  ok(input.actions.python===0&&input.actions.Lean===0&&input.actions.provider===0&&input.actions.original===0&&input.actions.refs===0&&input.actions.accepted_native_repeats===0,"no runtime/native/provider/ref or old proof suite");
  return {schema:"p196-remaining5-actual349-primary-focused-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL349_BOUND_CURRENT_EXECUTION_UNBOUND",checks:checks.length,items:checks,
    pairs:15,stages,positions,scope:{modules:5,endpoints:7,arguments:96,native_stages:15,prior_wall:221,prior_cpu:202,group_cap:1200},
    selected:Object.fromEntries(Object.entries(selected).map(([k,v])=>[k,v.record])),
    actual_current_parent:S.parent.artifact,actual_parent_archive_bytes_held:false,actual_native_execution:null,
    qualification:"Pure JavaScript exact-source/inverse/schema correspondence only. No Python AST/runtime, actual or synthetic remaining5 carrier execution, native gate, historical proof suite or provider action executed. Genuine past349 LOG/binding metadata was read from immutable Git only; original primary remains unrequested."};
}
