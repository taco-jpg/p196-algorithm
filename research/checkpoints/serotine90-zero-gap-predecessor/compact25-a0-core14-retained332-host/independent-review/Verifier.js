function verifyA0Retained332HostIndependent(input, U) {
  const checks = [];
  const add = (name, condition) => { checks.push({name, pass: !!condition}); if (!condition) throw new Error(name); };
  const eq = (a,b) => U.equalLosslessValues(a,b);
  const identity = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const pin = p => ({bytes:p.bytes,computed_git_blob:p.computed_git_blob || p.git_blob,sha256:p.sha256});
  const valid = x => eq(identity(x.raw),pin(x.record));
  const all = (s,parts) => parts.every(p=>s.includes(p));
  const block = (s,a,z) => { const start=s.indexOf(a); if(start<0)throw Error(a); const end=z?s.indexOf(z,start+a.length):-1; return s.slice(start,end<0?s.length:end); };
  add("source-only input schema",input.schema==="p196-a0-core14-retained332-host-independent-input-v1");
  add("complete original author input identity",valid(input.author_input)&&input.author_input.record.git_blob==="0f7c94f22e8415dc65de70f546ac22e59e37ceaa");
  const A=JSON.parse(input.author_input.raw), D=input.documents;
  for(const [name,x] of Object.entries(D))add("complete saved document "+name,valid(x));
  add("separate genuine failed332 attempt identity",valid(input.actual332_attempt)&&input.actual332_attempt.record.git_blob==="cd789522383861922e2476d3729533ee18c8c9fc");
  const index=JSON.parse(D.index.raw), contract=JSON.parse(D.contract.raw), attempt=JSON.parse(input.actual332_attempt.raw);
  const files=A.inverse.files, bySuffix=s=>{const f=files.filter(f=>f.path.endsWith(s));if(f.length!==1)throw Error("unique "+s);return f[0];};
  const host=bySuffix("/a0_host.py").after.body, selector=bySuffix("/compact_companion.py").after.body,
        workflow=bySuffix("/workflow.inactive.yml").after.body, spec=JSON.parse(bySuffix("/host-spec.json").after.body),
        activation=JSON.parse(bySuffix("/run-activation.json").after.body), component=bySuffix("/a0_core14.py").after.body,
        scope=JSON.parse(bySuffix("/scope.json").after.body), transport=bySuffix("/helpers/custody_transport.py").after.body,
        output=JSON.parse(A.producers.output31_contract.body);
  add("fourteen full file pairs",files.length===14&&A.inverse.complete_files===14);
  let stages=0, positions=0;
  for(const f of files){
    let current=f.before.body, ok=eq(identity(current),f.before.record)&&eq(identity(f.after.body),f.after.record);
    for(const s of f.stages){
      ok=ok&&eq(identity(current),s.before);
      if(s.kind==="create"){ok=ok&&current===""&&s.old==="";current=s.new;}
      else {
        ok=ok&&current.split(s.old).length-1===s.occurrences&&s.positions.length===s.occurrences;
        let previous=-1;
        for(const p of s.positions){ok=ok&&p.before_offset>previous&&p.old_bytes===U.utf8Encode(s.old).length&&p.new_bytes===U.utf8Encode(s.new).length;previous=p.before_offset;}
        for(const p of [...s.positions].reverse()){
          ok=ok&&current.slice(p.before_offset,p.before_offset+s.old.length)===s.old;
          current=current.slice(0,p.before_offset)+s.new+current.slice(p.before_offset+s.old.length);
        }
      }
      ok=ok&&eq(identity(current),s.after); stages++;positions+=s.positions.length;
    }
    ok=ok&&current===f.after.body;
    for(const s of [...f.stages].reverse()){
      ok=ok&&eq(identity(current),s.after);
      if(s.kind==="create")current="";
      else for(const p of [...s.positions].reverse()){
        ok=ok&&current.slice(p.after_offset,p.after_offset+s.new.length)===s.new;
        current=current.slice(0,p.after_offset)+s.old+current.slice(p.after_offset+s.new.length);
      }
      ok=ok&&eq(identity(current),s.before);
    }
    add("whole forward and reverse derivation "+f.path,ok&&current===f.before.body);
  }
  add("83 stages and125 exact positions",stages===83&&positions===125&&A.inverse.complete_stages===83&&A.inverse.positioned_spans===125);
  add("nine unchanged component/helper bodies",files.filter(f=>f.classification==="literal_frozen_copy").length===9&&files.filter(f=>f.classification==="literal_frozen_copy").every(f=>f.before.body===f.after.body&&f.stages.length===0));
  const expectedSelected={host:"e6d72d14f956efd8015f396997c2912d75c168b6",spec:"2180cc2a30ff72b2b15c7befb0d07aa02df4fcc2",selector:"fc7aaddaa8020483fa07cc8362042a7c830ed0a3",workflow:"ecea590ee98f6a4cdd57eaf669d89e3cc2dade69",activation:"747225bd29edcae14ce3ce9f2e507d71d42c35d6"};
  add("five frozen selected host identities",Object.entries(expectedSelected).every(([k,v])=>A.selected[k].computed_git_blob===v&&eq(A.selected[k],index.selected[k])));
  add("frozen A0 source controller and scope",spec.component.controller.computed_git_blob==="75e29e5d682c5602c30a1350a1b6f6f58f2746bf"&&spec.component.spec.computed_git_blob==="4cdd7d8206cc1c6694afe1f0a6f5851908c32c92"&&bySuffix("/AZeroMinimumWidthResidueCore.lean").after.record.computed_git_blob==="a0a22ca5f85f08e200d3601cc96a6758d24bb020"&&bySuffix("/AZeroMinimumWidthResidueCore.full.lean").after.record.computed_git_blob==="b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e");
  add("entire14 bodies mapped to exact22 publication leaves",index.publication.length===21&&index.total_publication_files_including_index===22&&new Set(index.publication.map(x=>x.path)).size===21&&files.every(f=>{const row=index.publication.find(x=>x.path===f.path);return row&&eq(pin(row),f.after.record);}));
  const bodies=new Map(files.map(f=>[f.path,f.after.body]));
  const directory=index.directory;
  for(const [name,raw] of [["FullInverse.json",JSON.stringify(A.inverse,null,2)+"\n"],["AuthorInput.json",input.author_input.raw],["AuthorVerifier.js",D.verifier.raw],["AuthorChecks.json",D.checks.raw],["HostContract.json",D.contract.raw],["AuthorReview.json",D.author_review.raw],["Notes.md",D.notes.raw]])bodies.set(directory+"/"+name,raw);
  add("all21 publication records authenticate complete bodies",index.publication.every(p=>bodies.has(p.path)&&eq(identity(bodies.get(p.path)),pin(p)))&&index.self_publication_path===directory+"/INDEX.json");
  for(const [name,p] of Object.entries(A.producers))add("complete producer/interface body "+name,eq(identity(p.body),p.record));
  add("one observed new author99 reproduction only",input.author_reproduction.passed===99&&input.author_reproduction.exact===true&&input.author_reproduction.execution_count===1&&input.author_reproduction.result_git===D.checks.record.git_blob&&input.author_reproduction.old_component_suites_rerun===false);
  add("current332 exact fixed artifact",eq(spec.parent.artifact,{id:17957133940,bytes:671903562,sha256:"907546306508adf0c27aac7116b1c760ff07d9b28838a262d225b94fdffec08a"})&&eq(spec.parent,A.known_current332));
  add("manifest exact identity with unheld-body qualification",spec.parent.manifest_record.computed_git_blob==="17038efa1ad063d802c4cb53049cc70dd7f59719"&&spec.parent.manifest_record.bytes===48040&&index.current_carrier.manifest_body_held===false&&input.review_boundary.manifest_body==="ARTIFACT_ONLY_NOT_ACQUIRED");
  add("actual332 failure execution matches retained source",["source_commit","run_id","job_id","attempt"].every(k=>attempt[k]===spec.parent[k])&&attempt.status==="FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="01-compile"&&eq(attempt.accepted_fresh_modules,{})&&attempt.completed_stage_records.length===1&&attempt.completed_stage_records[0].status==="FAILED");
  add("new A0 begins without N4 acceptance or native charge transfer",spec.component.prior_A0_native_attempts===0&&spec.parent.fresh_objects_installed===0&&spec.native_component_unchanged===true&&contract.scope.new_modules===1);
  add("exact1module2endpoints14args3stages",eq(spec.component.unchanged_scope,{new_modules:1,full_endpoints:2,explicit_arguments:14,native_stages:3})&&eq(contract.scope.full_arguments,[7,7])&&eq(contract.scope.stages,["01-compile","02-replay","03-audit"]));
  add("exact context25/60 then62 then26/63",spec.counts.parent_objects===25&&spec.counts.parent_context_files===60&&spec.counts.initial_context_files===62&&spec.counts.final_objects===26&&spec.counts.final_context_files===63);
  add("no accepted recompile replay audit or ledger credit",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>spec.counts[k]===0));
  add("native strict finite limits unchanged",eq(spec.native_limits,scope.limits)&&spec.native_limits.overall_wall_seconds===1800&&spec.native_limits.overall_cpu_seconds===1800&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.cleanup_wall_seconds===3&&spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1&&spec.native_limits.default_stack_unchanged===true);
  add("finite host archive and collection bounds",spec.limits.prepare_wall_seconds===1200&&spec.limits.download_wall_seconds===900&&spec.limits.collection_wall_seconds===300&&spec.limits.parent_max_archive_bytes===1610612736&&spec.limits.collection_total_bytes===4294967296&&spec.limits.collection_file_limit===4096);
  add("separate local compact320 fixed original authority",spec.compact_parent.artifact.id===17951617177&&spec.compact_parent.artifact.bytes===622486777&&spec.compact_parent.primary_artifact.id===17951910982&&spec.compact_parent.selection_record===null&&spec.compact_parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP");
  add("host inherits exactly pinned transport",all(host,["class AZeroHost(h.RemainingFourHost):","cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"])&&eq(identity(transport),A.transport.literal)&&eq(A.transport.invoked_methods,["remaining","auth_headers","current_job","response_parent","acquire","zip_members","read_member","stream_member"]));
  add("known source and safe parser gate precede request",all(host,["ast.parse(own_raw.decode(\"utf-8\")","ast.parse(selector_raw.decode(\"utf-8\")","provider_requests_before_source_gate=0"])&&all(workflow,["before any intake","a0_host.py preflight","a0_host.py run"])&&workflow.indexOf("a0_host.py preflight")<workflow.indexOf("a0_host.py run"));
  const pre=block(host,"def source_preflight","class AZeroHost");
  add("exact two activation paths and sole parent",all(pre,["== [source[\"source_commit\"], activation[\"base_commit\"]]","len(delta) == 5","changed == {w[\"active_path\"]: \"A\", w[\"activation_path\"]: \"M\"}","--untracked-files=all","Dirty source checkout"]));
  add("current template remains NULL",activation.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null)&&activation.parent_artifact_id===17957133940);
  add("reviewed activation pins and base-only mutation",all(pre,["active == inactive and active_record == inactive_record","Wrong companion source","template.update(state=\"INACTIVE_SOURCE_ONLY\", base_commit=None","Reviewed source changed after the clean base"]));
  add("all13 gated source paths covered by sparse checkout",spec.source_files.length===9&&spec.source_files.every(r=>files.some(f=>f.path===r.path&&eq(f.after.record,pin(r))))&&workflow.includes("/"+spec.component.directory+"/")&&workflow.includes("/"+directory+"/")&&workflow.includes("/.github/workflows/"));
  add("workflow one exact trigger and read permissions",workflow.includes("      - "+spec.workflow.active_path)&&workflow.includes("      - "+spec.branch)&&workflow.includes("  contents: read\n  actions: read")&&!workflow.includes("workflow_dispatch")&&workflow.includes("cancel-in-progress: false"));
  const method=n=>{const at=transport.indexOf("    def "+n+"(");if(at<0)throw Error(n);const stop=transport.indexOf("\n    def ",at+1);return transport.slice(at,stop<0?transport.length:stop);};
  add("one current attempt job binding",all(method("current_job"),["c[\"endpoint_template\"].format(run_id=self.source[\"run_id\"])","self.counts[\"current_job_metadata_requests\"] == 0","self.job_id"])&&spec.current_job_metadata.endpoint_template.endsWith("/attempts/1/jobs?per_page=100")&&spec.current_job_metadata.requests===1);
  add("one current332 endpoint uses selected parent only",all(method("response_parent"),["self.spec[\"parent\"][\"artifact\"][\"id\"]","self.counts[\"parent_archive_endpoint_requests\"] == 0","self.counts[\"parent_archive_endpoint_requests\"] = 1","error.code == 302","NoRedirect()"]));
  add("signed storage receives no bearer and no retry",all(method("response_parent"),["parts.scheme == \"https\"","parts.username is None and parts.password is None","headers={\"User-Agent\":","self.counts[\"parent_storage_transfers\"] = 1","response.status != 200"])&&!method("response_parent").slice(method("response_parent").indexOf("# Neither the signed URL")).includes("self.auth_headers"));
  add("download retains partial and exact final hashes",all(method("acquire"),["self.spec[\"parent\"][\"artifact\"]","self.spec[\"paths\"][\"partial\"]","digest.hexdigest() == art[\"sha256\"]","os.fsync","self.spec[\"paths\"][\"archive\"]"]));
  add("safe unique bounded ZIP leaves and expansion",all(method("zip_members"),["len(infos) <= maximum_entries","info.orig_filename == info.filename","name not in names","not info.flag_bits & 1","stat.S_IFREG","total <= total_limit","not (set(members) & directories)"]));
  add("JSON and binary members authenticate full byte identities",all(method("read_member"),["small_json_bytes","expected_record(identity(raw), projected(expected)"])&&all(method("stream_member"),["os.O_EXCL","os.O_NOFOLLOW","count <= info.file_size","sha.update(block)","gh.update(block)","expected_record(rec, projected(expected)","os.fsync"]));
  const auth=block(host,"    def authenticate_compact332","    def actual_component_binding");
  add("whole147 ZIP manifest and146 rows bijection",all(auth,["len(members) == p[\"regular_files\"] == 147","len(rows) == 146","set(members) == set(rows) | {p[\"manifest_member\"]}","sum(info.file_size for info in members.values()) == p[\"total_uncompressed_bytes\"]"]));
  add("complete record type shape and physical prefix",all(auth,["set(record) == {\"bytes\", \"sha256\", \"computed_git_blob\"}","name.startswith(prefix)","members[name].file_size == record[\"bytes\"]","sum(row[\"bytes\"] for row in rows.values())"]));
  add("original selector and producer pins retained",all(auth,["p[\"selector_record\"]","p[\"producer_controller_record\"]","p[\"producer_spec_record\"]","original_controller == [p[\"producer_controller_record\"]]","original_spec == [p[\"producer_spec_record\"]]"]));
  add("original upload unknown size remains NULL",all(auth,["upload[\"outcome\"] == \"success\"","upload[\"artifact_id\"] != p[\"artifact\"][\"id\"]","upload[\"archive_bytes\"] is None"]));
  add("binding full inventory and request custody required",all(auth,["binding[\"status\"] == \"COMPLETE_OUTPUT_INVENTORY\"","binding[\"request_counts\"] == expected_counts","binding[\"custody_errors\"] == []","binding[\"unverified_diagnostic_files\"] == {}","binding[\"fallback_upload_paths\"] == []"]));
  add("exact primary subset without suffix inference",all(auth,["set(rows) == {prefix + name for name in selected} | {binding_name}","name == p[\"compact_member\"] or name.startswith(tuple(p[\"selection_prefixes\"]))","expected_record(rows[prefix + name], original_files[name]","exact paths, no suffix matching"]));
  add("whole329 exclusion remains explicit historical custody",all(auth,["prefix + \"original/current329.zip\" not in rows","manifest[\"excluded_whole_current329_record\"]","manifest[\"original_parent_current329\"] == binding[\"parent_current329_artifact\"]","\"whole329_reconstructed\": False"]));
  add("carried320 joined through manifest and primary record",all(auth,["compact_record[\"bytes\"] == compact_authority[\"bytes\"]","compact_record[\"sha256\"] == compact_authority[\"sha256\"]","manifest[\"compact320_artifact\"] == compact_authority","projected(binding[\"retained_compact320_record\"])"]));
  add("every selected file streamed into retained primary",all(auth,["for name in sorted(rows):","self.stream_member(archive, members[name], rows[name], destination)","snapshot / safe_relative(p[\"manifest_member\"])","self.parent_member_records = rows"]));
  add("physical source result job attempt joins",all(auth,["for observed in (result, job, attempt):","observed[\"base_commit\"] == source[\"base_commit\"]","(\"source_commit\", \"run_id\", \"job_id\", \"attempt\")"]));
  add("genuine failed332 cannot become fresh acceptance",all(auth,["attempt[\"accepted_fresh_modules\"] == {}","attempt[\"last_started_stage\"] == \"01-compile\"","not any(row[\"status\"] == \"PASS\"","binding[\"observed_fresh2_acceptance\"] is None","\"current332_native_outputs_installed\": 0"]));
  add("old failure manifest/result qualification is exact",all(auth,["attempt[\"failure\"] == result[\"native_failure\"]","observation[\"host_status\"] == result[\"status\"]","observation[\"scoped_acceptance_status\"] is None","\"native_acceptance_claimed\": False"]));
  const bind=block(host,"    def actual_component_binding","    def execute_component"), execute=block(host,"    def execute_component","    def run");
  add("component original NULL template and25 authority protected",all(bind,["binding[\"parent\"] == self.scope[\"admitted_parent\"]","require(binding[name] is None","Inactive compact input contains guessed measured fields","selection_record=parent[\"selection_record\"]"]));
  add("runtime restore uses only local320 then unchanged A0 class",all(execute,["self.component.CompactInput(self.scope, binding)","prepared.authenticate().materialize_runtime()","prepared.archive == self.out / self.spec[\"paths\"][\"compact_archive\"]","self.component.AZeroCore(self.scope, self.scope_raw, binding, bound_raw, prepared)"]));
  add("source and binding protected before native",all(execute,["pre-native source","gate.protected_inputs[str(path)] = protected","gate.protected_inputs[str(binding_path)]","binding.root.original.json"]));
  add("close exports on errors and rejects export failure",all(execute,["finally:","gate.close_receipt(failure)","require(failure is None and not gate.export_errors","FAILED_BEFORE_NATIVE"]));
  add("authentication completes before component dispatch",all(host,["self.current_job(token)\n        path = self.acquire(token)\n        self.authenticate_compact332(path)\n        self.execute_component()"]));
  add("failure receipt never claims new accepted parent",all(block(host,"    def close","def collect"),["\"original332_new_accepted_objects\": 0","\"accepted_prefix_recompilations\": 0","\"accepted_prefix_replays\": 0","\"historical_archive_endpoint_requests\": 0","FAILED_NO_FULL_A0_CORE14_ACCEPTANCE"]));
  const collect=block(host,"def collect","def main");
  add("measured request counters read before large hashes",collect.indexOf("Observe the small original counter")<collect.indexOf("for directory, dirs, names in os.walk")&&all(collect,["observed[k] in (0, 1)","request_counts_known","counts is not None"]));
  add("owned input and child moved once with fallback",all(collect,["os.rename(path, target)","path.stat().st_dev == out.stat().st_dev","fallback.append(str(path))","\"relocated_once\": relocation"]));
  add("whole and partial current332 plus local320 retained",all(collect,["\"whole_current332_verified\": verified","\"retained_compact320_verified\": compact_verified","\"unverified_diagnostic_files\": unverified","UNVERIFIED_DIAGNOSTIC_BYTES","input/runtime-cache/exact-r95.zip"]));
  add("bounded collection cannot silently assert complete on errors",all(collect,["collection_wall_seconds","collection_file_limit","collection_total_bytes","\"PARTIAL_OUTPUT_INVENTORY\"","require(not errors and not unverified","\"native_acceptance_claimed_by_collector\": False"]));
  add("always primary includes hidden and failed-move fallbacks",all(workflow,["id: collect\n        if: always()","id: primary\n        if: always()","include-hidden-files: true","p196-original18-standalone","p196-a0-core14-compact25-input","compression-level: 0"]));
  add("full primary and optional companion order",workflow.indexOf("id: primary")<workflow.indexOf("id: compact")&&all(workflow,["steps.primary.outcome == 'success'","continue-on-error: true","steps.compact.outputs.selected == 'true'","timeout-minutes: 5"]));
  add("exact selector host pin",all(selector,["e6d72d14f956efd8015f396997c2912d75c168b6","MAX_SELECTED_BYTES = 1610612736","MAX_FILES = 1024","MAX_WALL_SECONDS = 240"]));
  add("optional budget retains job margin",all(selector,["3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60","original job metadata for optional deadline","job_meta[\"head_sha\"] == current[\"source_commit\"]"]));
  add("companion requires complete verified primary",all(selector,["binding[\"status\"] == \"COMPLETE_OUTPUT_INVENTORY\"","binding[\"whole_current332_verified\"] is True","binding[\"retained_compact320_verified\"] is True","binding[\"fallback_upload_paths\"] == []","PRIMARY_UPLOAD_OUTCOME"]));
  add("selection uses current prefixes plus two exact provenance files",eq(spec.companion.preserved_parent_metadata,["parent332/p196-n4-spatial-retained329-companion/selection.json","parent332/p196-n4-spatial-retained329-evidence/artifact-bindings.json"])&&all(selector,["len(parent_metadata) == 2","name.startswith(PREFIXES)","or name in parent_metadata","spec[\"paths\"][\"archive\"] not in selected_names","spec[\"paths\"][\"partial\"] not in selected_names"]));
  add("all current source and evidence prefix preserved",all(selector,["PREFIXES = (\"source/\", \"metadata/\", \"receipts/\", \"child/context/\", \"child/evidence/\")","for path, expected in source[\"source_records\"].items()","Selected current source body is absent"]));
  add("companion no recursive bytes copies or native credit",all(selector,["\"parent332_full_payloads_in_companion\": False","\"recursive_history_copies\": 0","\"copies\": 0, \"hardlinks\": 0","\"provider_requests\": 0, \"native_processes\": 0","\"native_acceptance_claimed_by_selector\": False"]));
  add("selection rehash and binding epoch protected",all(selector,["host.file_record(path, files[name][\"bytes\"], tick=remaining)","host.expected_record(record, files[name]","unchanged original complete primary binding","total + len(raw) <= MAX_SELECTED_BYTES"]));
  add("companion actual failed and successful outcomes remain separate",all(selector,["HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW","HOST_FAILED; retained original receipts do not override that outcome","if success:","attempt is not None and acceptance is not None","result[\"failure\"] is not None"]));
  add("optional omission cannot truncate primary or imply native success",all(selector,["COMPANION_OMITTED","selected","native_acceptance"])&&all(contract.bounded_companion.qualification,["Omission does not change native status"]));
  add("outputs outside sealed primary and safe multiline channel",all(selector,["companion = tmp / COMPANION_DIRECTORY","os.O_NOFOLLOW","os.O_APPEND","delimiter not in value","manifest_path = companion / \"selection.json\""]));
  const expectedRaw=["a0-core14-parent-validation.json"];
  for(const tag of ["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"]){
    for(const name of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+tag+"/"+name);
    if(tag.startsWith("compiler-"))expectedRaw.push(tag+".json");
    else {expectedRaw.push("stage-inputs/"+tag+".json");expectedRaw.push("stage-results/"+tag+".json");}
  }
  expectedRaw.push("a0-core14-acceptance.json","attempt-result.json");
  add("literal31 success export names independently counted",expectedRaw.length===31&&new Set(expectedRaw).size===31&&eq(expectedRaw,output.success_raw_export.members)&&eq(expectedRaw,contract.output31.raw_success_members));
  add("one compile replay audit only and full7+7 unchanged",eq(contract.scope.stages,["01-compile","02-replay","03-audit"])&&output.success_raw_export.native_processes===3&&output.success_raw_export.compiler_processes===2&&output.exact_scope.explicit_arguments===14);
  add("raw partial prefixes preserved without fake31",output.partial_failure.no_assumed_empty_streams===true&&output.success_raw_export.empty_files===null&&output.success_raw_export.chunks===null&&all(component,["self.export(\"required\", \"attempt-result.json\")","self.raw_exporter.collect_existing()","partial_object_presence_is_not_acceptance"]));
  add("future actual authority remains unobserved",contract.activation.base===null&&contract.activation.root_host_review===null&&contract.activation.fresh_carrier_clearance===null&&contract.output31.future_run===null&&contract.output31.future_result===null);
  add("source review scope and authored baseline disclosed",input.review_boundary.reviewer_authored_frozen_A0_component===true&&input.review_boundary.new_host_selector_authored_by_other_agent===true&&input.review_boundary.all_new_host_selector_workflow_spec_bodies_read===true);
  add("no historical proof suites or runtime tools",["old_component_suites_rerun","python_execution","python_ast_execution","native_processes","provider_archive_requests","provider_log_requests","ref_actions"].every(k=>input.review_boundary[k]===0));
  return {schema:"p196-a0-core14-retained332-host-independent-checks-v1",status:"PASS_SOURCE_ONLY_NO_CONCRETE_BLOCKER",passed:checks.length,failed:0,checks,summary:{runtime_files:14,publication_files:22,inverse_pairs:14,inverse_stages:83,inverse_positions:125,literal_component_helper_files:9,source_gated_paths:13,source_only:true,author99_reproduced_once:true,old_component_suites_rerun:0,python_ast_execution:0,provider_requests:0,native_processes:0,refs:0,manifest_body:"ARTIFACT_ONLY_NOT_ACQUIRED",carrier:"ROOT_RESERVED_NOT_ACQUIRED",future_native:null}};
}
