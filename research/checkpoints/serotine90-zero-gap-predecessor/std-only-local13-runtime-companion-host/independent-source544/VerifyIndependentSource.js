/* Focused source-data review of the frozen Std9 runtime-companion host.
 * No Python, Lean, provider, archive, original-LOG, actual verifier, decoder, or fixture invocation.
 * A confirmed source-path mismatch is the intended BLOCKED verdict, not an executed host failure.
 */
function reviewStd9RuntimeCompanionSource(input, U) {
  "use strict";
  const checks=[];
  function need(ok,id,detail) {
    if(!ok) throw new Error("Std9 independent source review: "+id);
    checks.push({id,status:"PASS",...(detail===undefined?{}:{detail})});
  }
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  function record(raw){return U.rawIdentity(U.utf8Encode(raw,33554432));}
  function exact(row,pin,label){
    need(row&&typeof row.body==="string"&&row.record&&row.record.computed_git_blob===pin,label+".pin");
    const r=record(row.body); need(eq(r,row.record),label+".bytes_sha_git");
    return row.body;
  }
  const A=JSON.parse(exact(input.author_index,"42e9f8e45f971f03e8b7c17e463a58cdadb4e37c","author_index"));
  const I=JSON.parse(exact(input.author_source_input,"1e69abbef6e8d24fb0099f1aacc0233d0d6704b7","complete_source_input"));
  need(input.schema==="p196-std9-runtime-companion-independent-source-input-v1","input.schema");
  need(input.actual_input===null&&input.execution===null,"no_actual_input_or_execution");
  need(eq(input.operations,{Python:0,Lean:0,provider:0,archive:0,original_LOG:0,ref:0,actual_verifier:0,decoder:0,synthetic_fixture:0,author338_reruns:0,old_native_suites:0}),"operations_zero");
  const P=I.pool;
  need(Object.keys(P).length===34,"complete_body_pool34");
  for(const [pin,row] of Object.entries(P)) exact(row,pin,"pool."+pin);
  exact(I.utility,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","byte_utility");
  const raw=pin=>{need(!!P[pin],"body_exists."+pin);return P[pin].body;};
  const host=raw("29556893c8889b87039e0b8e56a9d110bd80329a");
  const spec=JSON.parse(raw("ad2c06ac5774efd093ea97d10d880d29141566b2"));
  const workflow=raw("8c62a22057822ef9381a9df01b3b60096ae082c4");
  const inactive=JSON.parse(raw("8e7aec8f1c4f1d1d040e0514f84fe3a41eee185d"));
  const producer=raw("a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b");
  const producerSpec=JSON.parse(raw("8e25d5a4f9c4ef74991996335810eb7d13d9ac1e"));
  const selector=raw("4a9d240993ef0f8cf74e3f0fd02e961a1784b509");
  const producerWorkflow=raw("0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b");
  const component=raw("4fcc9a5c62f093f18576470d8976c6d3e1d5690f");
  const scope=JSON.parse(raw("3c6049d2ba22d772a3fc49fd86c7fff87ce538bf"));
  const transport=raw("cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
  const runtime=raw("9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  const output=JSON.parse(raw("054e1c01aa2d8339d943a7daa3f1326f4a7cfcbc"));
  const rtAuthority=JSON.parse(raw("4d53fba5fb3110d59fcbfaed1c7fda35851f5f9c"));
  const iv=JSON.parse(raw("6169ec87662373e354181a30bfa67c2b38650afa"));
  const count=(s,x)=>s.split(x).length-1;
  const has=(s,x,id)=>need(s.includes(x),id);
  const ordered=(s,parts,id)=>{
    let at=-1;
    for(const x of parts){const n=s.indexOf(x,at+1);need(n>=0,id+"."+x.slice(0,60));at=n;}
  };
  const cut=(s,a,b)=>{const start=s.indexOf(a),end=s.indexOf(b,start+a.length);need(start>=0&&end>start,"source_span."+a);return s.slice(start,end);};
  need(A.status==="SEALED_338_SOURCE_ONLY_INACTIVE_NO_COMPANION_ASSUMED","author.source_status");
  need(A.runtime_path_count===15&&A.unchanged_native_paths===9&&A.new_runtime_paths===6,"author.runtime_counts");
  need(A.source_checks_passed===338,"author338_record_only");
  need(I.existing_reviews.all_reexecuted===false,"inherited_reviews_not_reexecuted");
  need(I.runtime.length===15&&new Set(I.runtime.map(r=>r.path)).size===15,"runtime15_unique");
  need(spec.source_files.length===11&&new Set(spec.source_files.map(r=>r.path)).size===11,"source_files11_unique");
  for(const row of spec.source_files){
    const r=I.runtime.find(x=>x.path===row.path);need(!!r,"source.runtime_join."+row.path);
    const normalized={bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256};
    need(eq(normalized,P[r.body_ref].record),"source.record_join."+row.path);
  }
  for(const row of I.runtime) {
    const p=A.publication_paths.find(x=>x.path===row.path);
    need(!!p&&eq(p.record,P[row.body_ref].record),"publication.runtime."+row.path);
  }
  need(A.publication_count_excluding_index===26&&A.publication_paths.length===26,"publication26");
  need(new Set(A.publication_paths.map(r=>r.path)).size===26,"publication_unique");
  for(const row of A.publication_paths.filter(r=>P[r.record.computed_git_blob])){
    need(eq(row.record,P[row.record.computed_git_blob].record),"publication.body."+row.path);
  }

  need(iv.pairs.length===15&&iv.construction_segments.length===4,"inverse15_and4");
  need(eq(iv.counts,{runtime_pairs:15,unchanged_native_pairs:9,new_runtime_files:6,construction_pairs:4,construction_edit_positions:14}),"inverse.counts");
  need(iv.pairs.filter(p=>p.before_ref===p.after_ref).length===9&&iv.pairs.filter(p=>p.before_ref===null).length===6,"inverse.literal9_creation6");
  for(const p of iv.pairs){
    const row=I.runtime.find(r=>r.path===p.path);need(!!row&&row.body_ref===p.after_ref,"inverse.path."+p.path);
    need(!!P[p.after_ref]&&(p.before_ref===null||!!P[p.before_ref]),"inverse.complete_pair."+p.path);
    if(p.before_ref!==null)need(P[p.before_ref].body===P[p.after_ref].body,"inverse.literal."+p.path);
  }
  let edits=0;
  for(let j=0;j<iv.construction_segments.length;j++){
    const p=iv.construction_segments[j];let now=raw(p.before_ref);
    for(let k=0;k<p.edits.length;k++){
      const e=p.edits[k];need(Number.isSafeInteger(e.offset)&&e.offset>=0,"inverse.offset."+j+"."+k);
      need(now.slice(e.offset,e.offset+e.removed.length)===e.removed,"inverse.forward_match."+j+"."+k);
      now=now.slice(0,e.offset)+e.inserted+now.slice(e.offset+e.removed.length);edits++;
    }
    need(now===raw(p.after_ref),"inverse.forward_whole."+j);
    for(let k=p.edits.length-1;k>=0;k--){
      const e=p.edits[k];need(now.slice(e.offset,e.offset+e.inserted.length)===e.inserted,"inverse.backward_match."+j+"."+k);
      now=now.slice(0,e.offset)+e.removed+now.slice(e.offset+e.inserted.length);
    }
    need(now===raw(p.before_ref),"inverse.backward_whole."+j);
  }
  need(edits===14,"inverse.positions14");
  need(iv.host_assembly.parts.map((p,j)=>raw(p)+iv.host_assembly.separator_after_parts[j]).join("")===host,"inverse.host_assembly_exact");
  need(iv.native_changes===0&&iv.provider_actions===0&&iv.ref_actions===0,"inverse.no_native_provider_ref");
  need(iv.history_qualification.includes("computed-only"),"draft_history_qualification");

  for(const k of ["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact_name","manifest_record","primary_binding_record","primary_payload_files","root_runtime_authority_record","observed_selection"])
    need(spec.parent[k]===null,"unbound.parent."+k);
  for(const k of ["artifact","primary_artifact"]) for(const [f,v] of Object.entries(spec.parent[k]))need(v===null,"unbound.parent."+k+"."+f);
  for(const [k,v] of Object.entries(spec.future))need(v===null,"unbound.future."+k);
  for(const k of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])need(inactive[k]===null,"unbound.activation."+k);
  need(inactive.state==="INACTIVE_SOURCE_ONLY","inactive.state");
  need(rtAuthority.state==="UNBOUND_TEMPLATE_NOT_AUTHORITY","authority.template_not_receipt");
  need(Object.values(rtAuthority.producer_execution).every(x=>x===null),"authority.execution_null");
  need(Object.values(rtAuthority.originals).every(x=>x.record===null&&x.body===null),"authority.originals_null");
  need(spec.parent.selection_required===true&&spec.parent.native_admission_required===false,"runtime_custody_only");
  const preflight=cut(host,"def source_preflight(","class StdRuntimeHost");
  ordered(preflight,["require_parent(spec)","validate_root_authority(spec, authority_raw)","return workspace,tmp,source,component,scope,scope_raw"],"source_authority_before_constructor");
  const main=cut(host,"def main():",'if __name__ == "__main__":');
  ordered(main,["source_preflight(spec,raw)","host = StdRuntimeHost(","host.run()"],"source_gate_before_requests");
  const run=cut(host,"    def run(self):","    def close(self, failure):");
  ordered(run,["require_parent(self.spec)","shutil.disk_usage","self.current_job(token)","self.acquire(token)","self.authenticate_companion(path)","self.materialize_runtime()","self.execute_component()"],"run_order");
  has(preflight,'{w["active_path"]:"A",w["activation_path"]:"M"}',"two_activation_paths");
  has(preflight,'== [source["source_commit"],activation["base_commit"]]',"single_clean_parent");
  has(preflight,'active == inactive',"literal_workflow_activation");
  has(preflight,'len(records) == 15',"preflight15");
  need(inactive.controller_git_blob===P["29556893c8889b87039e0b8e56a9d110bd80329a"].record.computed_git_blob&&inactive.spec_git_blob===P["ad2c06ac5774efd093ea97d10d880d29141566b2"].record.computed_git_blob&&inactive.workflow_git_blob===P["8c62a22057822ef9381a9df01b3b60096ae082c4"].record.computed_git_blob,"activation.selected_pins");
  has(workflow,"permissions:\n  contents: read\n  actions: read","workflow.read_only_permissions");
  has(workflow,"cancel-in-progress: false","workflow.no_cancellation");
  need(count(workflow,"if: always()")===2,"workflow.collect_and_upload_always");
  has(workflow,"include-hidden-files: true","workflow.hidden_evidence");
  has(workflow,"timeout --signal=TERM --kill-after=3s 3300s","workflow.finite_deadline");
  has(workflow,"ulimit -v 8388608","workflow8GiB");
  has(workflow,"timeout-minutes: 90","workflow_finite_job");
  for(const pin of ["29556893c8889b87039e0b8e56a9d110bd80329a","ad2c06ac5774efd093ea97d10d880d29141566b2"])has(workflow,pin,"workflow.pin."+pin);

  need(eq(spec.producer.scope,producerSpec.counts),"primary.selected_scope_literal");
  for(const [k,pin] of Object.entries({host:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",spec:"8e25d5a4f9c4ef74991996335810eb7d13d9ac1e",workflow:"0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b",selector:"4a9d240993ef0f8cf74e3f0fd02e961a1784b509"}))
    need(eq(spec.producer[k],P[pin].record),"producer.pin."+k);
  const companion=cut(host,"    def authenticate_companion(","    def extract_runtime_archive_only(");
  const manifestWriter=cut(selector,"    manifest = {","    raw = (json.dumps(manifest");
  const bindingWriter=cut(producer,'    result={"schema":"p196-foundation-full93-post-full34-recovery-complete-custody-v1"',"    record=new_json(");
  const fieldReads=(s,name)=>Array.from(s.matchAll(new RegExp("\\b"+name+'\\["([^"]+)"\\]',"g")),m=>m[1]).filter((x,i,a)=>a.indexOf(x)===i).sort();
  for(const key of fieldReads(companion,"m"))has(manifestWriter,'"'+key+'":',"manifest_writer_field."+key);
  for(const key of fieldReads(companion,"b"))has(bindingWriter,'"'+key+'":',"primary_writer_field."+key);
  has(companion,"set(members) == wanted and len(members) == 3","companion.exact3_bijection");
  need(spec.parent.regular_files===3&&spec.parent.archive_prefix==="","companion3_root");
  need(spec.producer.compact_member==="retained/compact320.zip"&&spec.producer.binding_member==="primary-artifact-bindings.original.json"&&spec.producer.selection_member==="selection.json","companion.exact_members");
  has(manifestWriter,'"files": {COMPACT_MEMBER: copied_compact, BINDING_MEMBER: copied_binding}',"selector.two_payloads");
  has(selector,'sorted([COMPACT_MEMBER, BINDING_MEMBER, "selection.json"])',"selector.complete_three_files");
  has(manifestWriter,'"payload_files": 2, "complete_artifact_regular_files": 3',"selector.counts");
  has(manifestWriter,'"archive_prefix": ""',"selector.no_prefix");
  has(bindingWriter,'"optional_companion_selected":False',"primary.preselection_false");
  has(companion,'b["optional_companion_selected"] is False',"reader.preselection_false");
  need(spec.producer.current_parent_descriptor.id===17975892589,"producer.exact_old369_identity_only");
  const authorityCheck=cut(host,"def validate_root_authority(","def source_preflight(");
  for(const name of ["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"]){
    has(producerWorkflow,"name: "+name,"producer.step."+name);has(authorityCheck,name,"authority.step."+name);
  }
  has(authorityCheck,'rows[0]["conclusion"] == "success"',"selected_upload_success_required");
  has(authorityCheck,'value["companion_upload_success"] is True',"no_selected_without_upload");
  has(authorityCheck,'selection["status"] == "SELECTED_COMPLETE_RUNTIME_COMPANION"',"no_omitted_companion_admission");
  has(authorityCheck,'row["expired"] is False',"unexpired_original_metadata");
  has(authorityCheck,'job["run_attempt"] == 1',"producer_attempt1");
  has(authorityCheck,'row["workflow_run"]["head_sha"] == p["source_commit"]',"producer_artifact_source_join");

  /* Confirm the concrete reader/writer defect; do not change the frozen source. */
  const init=cut(producer,"class Foundation93Host(","    def event(");
  has(init,'new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)',"blocker.literal_writer_preserves_paths");
  has(companion,'member = "source/"+relative.replace("/","__")',"blocker.literal_reader_flattens_paths");
  has(companion,'require(member in files, "Original primary lacks exact producer source "+relative)',"blocker.missing_member_guard");
  has(host,'new_bytes(self.out/"source"/relative.replace("/","__"), original, self.out, readonly=True)',"separate_current_writer_is_explicit");
  need(count(host,'relative.replace("/","__")')===2,"only_two_distinct_flattening_sites");
  need(Object.keys(spec.producer.source_records).length===17,"blocker.affects17_source_rows");
  const affected=[];
  for(const [path,rec] of Object.entries(spec.producer.source_records)){
    const actual="source/"+path,looked_up="source/"+path.replaceAll("/","__");
    need(path.includes("/")&&actual!==looked_up,"blocker.projection_diff."+path);
    affected.push({repository_path:path,producer_member:actual,consumer_lookup:looked_up,record:rec});
  }
  ordered(companion,['member = "source/"+relative.replace("/","__")','require(member in files,','self.extract_runtime_archive_only(compact_archive)'],"blocker.before_runtime_selection");
  need(input.finding_origin==="ZeroGapReview report relayed by Root; independently confirmed against complete selected bodies","finding_attribution");
  need(input.required_later_amendment==="Preserve repository-relative path in the producer-source reader; bind the actual later recovery producer separately.","amendment_scope");
  need(input.frozen_sources_modified===false,"frozen_sources_unchanged");

  const compact=cut(host,"    def extract_runtime_archive_only(","    def materialize_runtime(");
  need(spec.compact320.archive_files===212&&spec.compact320.selected_files===211,"compact212_211");
  need(spec.compact320.whole_record.bytes===622486777&&spec.compact320.whole_record.computed_git_blob==="23b23a543042e4c1725fe5554f66bb1b58b9f63f"&&spec.compact320.whole_record.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3","compact.immutable_identity");
  need(eq(spec.compact320.whole_record,spec.producer.compact_record),"companion_compact_same");
  for(const text of [
    'set(members) == set(rows)|{p["selection_member"]}',
    'set(relative_rows) == selected_names',
    'selection["file_count"] == 211',
    'total == selection["selected_byte_total"]',
    'relative != p["primary_binding_member"]',
    'expected_record(projected(binding["files"][relative]),projected(expected)',
    'destination = self.out/self.spec["paths"]["runtime_zip"] if relative == p["runtime_member"] else None',
    'self.stream_member(archive,members[prefix+relative],projected(expected),destination)',
    '"project_objects_installed":0',
    '"compact_disk_copies":0'
  ])has(compact,text,"compact."+text.slice(0,60));
  has(companion,'h.TimedSeekReader(compact_stream,producer["compact_record"]["bytes"],self.remaining)',"compact.virtual_seek_view");
  has(companion,"self.stream_member(archive,compact_info,producer[\"compact_record\"])","compact.whole_stream_hash_before_view");
  has(transport,'info.orig_filename == info.filename and name not in names and not info.flag_bits & 1',"zip.no_ambiguous_duplicate_encrypted");
  has(transport,'not (set(members) & directories)',"zip.no_file_directory_collision");
  has(transport,'total <= total_limit',"zip.expansion_bound");
  has(transport,'expected_record(rec, projected(expected), info.filename)',"zip.full_sha_git_size");
  has(transport,'with archive.open(info, "r") as source:',"zip.CRC_checked_complete_stream");
  has(transport,'count <= info.file_size',"zip.stream_size_bound");
  const acquire=cut(transport,"    def response_parent(","    def zip_members(");
  has(acquire,'self.counts["parent_archive_endpoint_requests"] == 0',"single_new_endpoint");
  has(acquire,'str(self.spec["parent"]["artifact"]["id"]) + "/zip"',"only_bound_current_endpoint");
  has(acquire,'headers={"User-Agent": "p196-original18-remaining5"}',"storage_without_bearer");
  has(acquire,'total == art["bytes"] and digest.hexdigest() == art["sha256"]',"whole_download_exact");
  has(acquire,'self.spec["limits"]["download_wall_seconds"]',"download_finite");
  has(acquire,"partial.rename(final)","partial_retained_until_authentication");

  const materialize=cut(host,"    def materialize_runtime(","    def prepare_component_binding(");
  for(const text of [
    'adapter = object.__new__(r95.RuntimeBootstrap)',
    'adapter.spec = {"runtime":self.spec["runtime"],"limits":self.spec["limits"]}',
    'adapter.runtime, adapter.scope, adapter.g = self.runtime,self.scope,self.g',
    'adapter.archive_record = self.runtime_archive_record',
    'adapter.out = self.out',
    'adapter.counts = {"runtime_archive_endpoint_request_attempts":0}',
    'adapter.remaining = self.remaining','adapter.event = self.event',
    'adapter.extract_runtime(runtime_path)'
  ])has(materialize,text,"runtime_adapter."+text.slice(0,65));
  const extraction=cut(runtime,"    def zip_member(","    def bind_child(");
  const attributeNames=Array.from(extraction.matchAll(/\bself\.([A-Za-z_]\w*)/g),m=>m[1]).filter((v,i,a)=>a.indexOf(v)===i).sort();
  need(eq(attributeNames,["archive_record","counts","event","g","out","remaining","runtime","runtime_receipt","scope","spec","zip_member"].sort()),"runtime_adapter_complete_attribute_set");
  for(const text of [
    'regular == rt["regular_file_count"] == 4672',
    'seen_leaves == leaves and extracted_bytes == total_bytes',
    'resolved.is_relative_to(self.runtime)',
    'self.g.runtime_inventory(self.scope, self.runtime, True)',
    '"mathematical_compilations": 0','"mathematical_replays": 0'
  ])has(extraction,text,"runtime."+text.slice(0,60));
  need(eq(spec.runtime,scope.runtime)&&eq(spec.native_limits,scope.limits),"literal_runtime_native_limits");
  need(scope.infrastructure.length===0&&scope.accepted_dependencies.length===0&&scope.parent_context.length===0,"native.zero_parent");
  need(eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(spec.native_prior_debits,{wall_seconds:0,cpu_seconds:0,reason:"This exact two-module Std-only cohort has no prior native attempt."}),"native.group1200_prior0");
  need(spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.one_cpu===true&&spec.native_limits.threads===1&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.cleanup_wall_seconds===3,"native.resource_bounds");
  need(spec.counts.new_modules===2&&spec.counts.full_endpoints===9&&spec.counts.explicit_arguments===6&&spec.counts.native_stages===6&&spec.counts.success_native_originals===50,"native.scope2_9_6_6_50");
  need(eq(spec.component.native_counts,scope.counts),"native.scope_counts_literal");
  need(eq(scope.targets.map(x=>x.imports),[["Std"],["P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle"]]),"only_Std_then_first_imports");
  need(scope.targets.flatMap(x=>x.full_statements).length===9&&scope.targets.flatMap(x=>x.full_statements).reduce((n,s)=>n+s.explicit_arguments,0)===6,"nine_full_callers_six_arguments");
  const prep=cut(host,"    def prepare_component_binding(","    def execute_component(");
  ordered(prep,["source_input_map","runtime_inventory","authority = {","self.component.check_binding","current-component-binding.json"],"binding.interface_order");
  for(const text of [
    '"project_objects_supplied":0','"provider_requests_by_component":0','"runtime_inventory_regular_files":4672',
    '"runtime_input_authority":{"state"'
  ].slice(0,3))has(prep,text,"binding."+text);
  has(prep,'runtime_input_authority={"state":"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME_INPUT"',"binding.native_authority_schema");
  has(prep,'record":native_pin(self.runtime_authority_record)',"binding.record_projection");
  const execute=cut(host,"    def execute_component(","    def run(self):");
  ordered(execute,["self.prepare_component_binding()","StdOnlyLocalThirteen(","gate.run()","gate.close_receipt(failure)","set(gate.exporter.completed) == expected_raw"],"native.literal_execution_order");
  has(execute,"gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}","native.context_empty_before_run");
  need(!host.includes("gate.compile(")&&!host.includes("gate.replay(")&&!host.includes("gate.audit("),"no_hidden_native_stages");
  const expected=new Set(["runtime-input-authority.original.json",scope.paths.preparation_receipt,scope.paths.acceptance_receipt,scope.paths.attempt_receipt]);
  for(const phase of ["before-native","after-native"]){
    const n="compiler-"+phase;expected.add(n+".json");
    for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.add("stages/"+n+"/"+t);
  }
  for(let i=1;i<=6;i++){
    const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];
    for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.add("stages/"+n+"/"+t);
    for(const t of ["stage-inputs","stage-results"])expected.add(t+"/"+n+".json");
  }
  need(expected.size===50&&eq([...expected].sort(),output.native_success_originals.slice().sort()),"output.literal_complete50");
  need(output.native_success_count===50&&output.runtime_authority_is_in_native50===true,"runtime_authority_already_native50");
  need(eq(output.separate_current_binding,spec.host_binding_export),"output.host_binding_contract");
  const exportCfg=spec.host_binding_export;
  need(exportCfg.prefix==="STD9_HOST_BINDING"&&exportCfg.first_transfer_id===9000000000&&exportCfg.maximum_files===1&&eq(exportCfg.members,["receipts/current-component-binding.json"]),"binding.separate1");
  need(exportCfg.native_raw_members_added===0&&exportCfg.missing_originals_synthesized===0&&exportCfg.original_bytes_rewritten===0,"binding.no_native_count_change");
  need(exportCfg.per_file_bytes===1048576&&exportCfg.total_original_bytes===1048576&&exportCfg.console_bytes===2097152&&exportCfg.chunk_raw_bytes===12288&&exportCfg.chunk_base64_bytes===16384&&exportCfg.wall_seconds===20,"binding.finite_caps");
  const exportBody=cut(host,"def export_original_component_binding(","def collect(spec):");
  for(const t of ['missing.append(member)','identity(raw) == record','emit("BEGIN", header)','emit("CHUNK",','emit("COMPLETE",','"native_raw_members_added": 0'])has(exportBody,t,"binding.frames."+t);
  has(exportBody,'record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)',"binding.complete_original_bytes");
  const collect=cut(host,"def collect(spec):","def main():");
  ordered(collect,["small-request-counter","export_original_component_binding","for kind,current,selected","os.walk(out"],"collection.measure_export_relocate_inventory");
  has(collect,"os.rename(path,target)","collection.single_relocation");
  has(collect,'fallback.append(str(path))',"collection.failures_preserved");
  has(collect,'"UNVERIFIED_DIAGNOSTIC_BYTES"',"collection.unverified_not_accepted");
  has(collect,'"native_acceptance_claimed_by_collector":False',"collection.no_native_credit");
  has(collect,'"optional_companion_selected":False,"expanded_runtime_upload_required":False',"collection.primary_only_runtime_not_uploaded");
  need(spec.limits.parent_max_archive_bytes===1073741824&&spec.limits.parent_expanded_bytes===1073741824&&spec.limits.download_wall_seconds===600&&spec.limits.prepare_wall_seconds===1800&&spec.limits.overall_host_wall_seconds===3300,"host.finite_parent_and_wall");
  need(spec.limits.collection_total_bytes===4294967296&&spec.limits.collection_file_limit===4096&&spec.limits.collection_wall_seconds===300,"collection.finite_bounds");

  return {
    schema:"p196-std9-runtime-companion-independent-source-checks-v1",
    status:"BLOCKED_SOURCE_ONLY_PRODUCER_SOURCE_PATH_PROJECTION_MISMATCH",
    checks_passed:checks.length,checks,
    reviewed_author_index:input.author_index.record,
    selected:{host:P["29556893c8889b87039e0b8e56a9d110bd80329a"].record,spec:P["ad2c06ac5774efd093ea97d10d880d29141566b2"].record,workflow:P["8c62a22057822ef9381a9df01b3b60096ae082c4"].record,inactive:P["8e7aec8f1c4f1d1d040e0514f84fe3a41eee185d"].record},
    confirmed_findings:[{id:"STD9-PRODUCER-SOURCE-PATH-01",severity:"runtime_blocker",origin:input.finding_origin,
      reader:{source:"29556893c8889b87039e0b8e56a9d110bd80329a",function:"authenticate_companion",lines:[462,463,464,465]},
      writer:{source:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",function:"Foundation93Host.__init__",lines:[319,320,321,322]},
      affected,required_later_amendment:input.required_later_amendment,
      observed_runtime_failure:false,inference:"The literal reader requests a different inventory member before runtime selection. This is a source-derived blocker, not a new execution observation."}],
    other_reviewed_boundaries:{complete_manifest_and_primary_field_names:true,exact_companion_members:3,compact_members:212,compact_payloads:211,runtime_regular_files:4672,project_objects_restored:0,native_success_originals:50,separate_binding_originals:1,new_modules:2,full_endpoints:9,explicit_arguments:6,stages:6,initial_context:[0,4],final_context:[2,6],group_seconds:[1200,1200],prior_debit:[0,0]},
    inverse:{runtime_pairs:15,literal_native_pairs:9,new_runtime_files:6,construction_pairs:4,positioned_changes:14,whole_forward_inverse:true},
    current_execution:null,current_carrier:null,activation_allowed:false,source_modifications:0,
    later_recovery_producer_amendment_required:true,
    authority_limit:"The frozen a56/8e25/0dc/4a9 producer cannot be relabeled as a later recovery producer. Actual372 supplied no eligible companion.",
    authorship_disclosure:"Reviewer authored the underlying Std9 native component and earlier independent failure review; ZeroGapReview authored this outer host. This review concerns new outer source/data joins and reuses the prior native496 verdict without rerunning it.",
    invoked:{source_data_checker:1,author338:0,old_native_suites:0,actual_verifier:0,decoder:0,synthetic_fixture:0,Python:0,Lean:0,provider:0,archive:0,original_LOG:0,ref:0}
  };
}
