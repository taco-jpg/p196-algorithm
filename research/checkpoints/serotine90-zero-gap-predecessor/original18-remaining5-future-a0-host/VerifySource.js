"use strict";
function verifyRemainingFiveFutureA0Host(input,U){
 const checks=[],ok=(label,v)=>{if(!v)throw Error(label);checks.push({label,status:"PASS"});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ident=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>["bytes","sha256","computed_git_blob"].every(k=>a[k]===b[k]);
 const inv=input.inverse,pool=inv.source_pool,pairs=Object.fromEntries(inv.pairs.map(p=>[p.name,p]));
 const body=n=>pool[pairs[n].after.body_ref].body,old=n=>pool[pairs[n].before.body_ref].body;
 ok("complete15-pair-inverse",inv.pairs.length===15&&inv.pair_count===15&&inv.changed_pairs===5&&inv.unchanged_pairs===10);
 for(const [git,row] of Object.entries(pool))ok("source:"+git,eq(ident(row.body),row.record)&&row.record.computed_git_blob===git);
 let stages=0;
 for(const pair of inv.pairs){
  const before=pool[pair.before.body_ref],after=pool[pair.after.body_ref];
  ok("pair:"+pair.name,eq(before.record,pair.before.record)&&eq(after.record,pair.after.record));
  let text=before.body;
  for(const [n,e]of pair.stages.entries()){
   ok("span:"+pair.name+":"+n,e.offset_units==="UTF16"&&Number.isSafeInteger(e.offset)&&e.offset>=0&&text.slice(e.offset,e.offset+e.before.length)===e.before);
   text=text.slice(0,e.offset)+e.after+text.slice(e.offset+e.before.length);stages++;
  }
  ok("forward:"+pair.name,text===after.body);
  text=after.body;
  for(const e of [...pair.stages].reverse()){
   if(text.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("inverse span:"+pair.name);
   text=text.slice(0,e.offset)+e.before+text.slice(e.offset+e.after.length);
  }
  ok("inverse:"+pair.name,text===before.body);
  if(pair.unchanged)ok("unchanged:"+pair.name,before.body===after.body&&pair.stages.length===0);
 }
 ok("76-exact-stages",stages===76&&inv.stage_count===76&&inv.position_count===76);
 for(const [n,r]of Object.entries(input.selected))ok("selection:"+n,eq(ident(body(n)),r.record)&&r.path===pairs[n].after.path);
 const s=JSON.parse(body("spec")),scope=JSON.parse(body("component-scope")),a=JSON.parse(body("activation"));
 const cb=JSON.parse(body("component-binding")),bs=JSON.parse(old("spec"));
 const h=body("host"),c=body("component-controller"),sel=body("selector"),wf=body("workflow"),p=s.parent,history=s.accepted340_carriage;
 const has=(code,...parts)=>parts.every(x=>code.includes(x));
 const tuple={new_modules:5,full_endpoints:7,explicit_arguments:96,native_stages:15};
 ok("frozen-component-authority",s.component.index==="0ea6cc358f2eae997e65167550ae58a1c371b206"&&s.component.independent_index==="3964d4e9d33f9cfd56f819e147e5f95fb106566f"
  &&ident(c).computed_git_blob==="e0e2726211c0956b150783fb0be7c4f4be921af5"&&ident(body("component-scope")).computed_git_blob==="0443ff1f0d43c83211cfbd82ba036d055be08e51");
 ok("50-input-map",s.source_files.length===50&&new Set(s.source_files.map(r=>r.path)).size===50&&same(s.source_files.slice(0,-1),input.component_runtime_inputs));
 ok("whole49-component-index",eq(ident(input.component_index_body),input.component_index_record)&&input.component_index_record.computed_git_blob===s.component.index&&JSON.parse(input.component_index_body).runtime_file_count===49);
 ok("literal5-7-96-15",same(s.component.unchanged_scope,tuple)&&scope.targets.length===5&&scope.counts.new_full_endpoints===7&&scope.counts.explicit_arguments===96&&scope.counts.native_stages===15);
 ok("strict25-28-29-34-epochs",Object.keys(scope.parent_context).length===60&&Object.keys(scope.merged_parent_context).length===71&&scope.counts.retained_parent_objects===29&&scope.counts.retained_parent_context_files===74&&scope.counts.initial_context_files===84&&scope.counts.final_context_objects===34&&scope.counts.final_context_files===89);
 ok("accepted340-not-new-target",same(s.component.accepted340,scope.accepted340)&&!scope.targets.some(r=>r.module===scope.accepted340.module));
 ok("prior221-202-not-refunded",same(s.component.prior_budget,scope.retry_budget)&&same(scope.retry_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202})&&same(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&scope.retry_budget.original329_doublecounted===false&&scope.retry_budget.accepted_prefix_cost_refunded===false);
 ok("same-finite-native-caps",same(s.native_limits,scope.limits)&&same(s.preparation_limits,scope.preparation_limits)&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60);
 const unchanged={"prefix-helper":"b1c0a13401cd131a495f0d29c31db9508270fd57","accepted-suppliers":"407d221861526c044ae7d059f8260a55a9e252fb","accepted-manifest":"246e23132c769c7be2b167f93e0d6a1d95a8d810","native-engine":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","native-exporter":"690777b2d99c3ea6284581dbe5f4f1c423d58e91","native-runtime":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","transport":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"};
 for(const [n,pin]of Object.entries(unchanged))ok("exact-helper:"+n,ident(body(n)).computed_git_blob===pin);
 ok("host-pin-chain",h.includes('SPEC_GIT = "'+input.selected.spec.record.computed_git_blob+'"')&&sel.includes("HOST = "+JSON.stringify(input.selected.host.record))&&a.controller_git_blob===input.selected.host.record.computed_git_blob&&a.spec_git_blob===input.selected.spec.record.computed_git_blob&&a.selector_git_blob===input.selected.selector.record.computed_git_blob&&a.workflow_git_blob===input.selected.workflow.record.computed_git_blob);
 ok("current-authority-null",Object.values(s.future).every(x=>x===null)&&a.state==="INACTIVE_SOURCE_ONLY"&&a.parent_artifact_id===null&&a.base_commit===null&&a.root_host_review===null&&a.fresh_carrier_clearance===null);
 const unbound=["source_commit","base_commit","run_id","job_id","attempt","manifest_record","selected_existing_files","regular_files","total_uncompressed_bytes","primary_binding_record","primary_payload_files","observed_host_status","observed_attempt_present","observed_attempt_status","observed_native_attempt_record","observed_acceptance_present","observed_acceptance_status","observed_acceptance_record","root_custody_review","source_object_current_location"];
 ok("parent-authority-null",unbound.every(k=>p[k]===null)&&Object.values(p.artifact).every(x=>x===null)&&Object.values(p.primary_artifact).every(x=>x===null)&&s.skeleton.actual_parent_authority_bound===false);
 ok("component-accepted340-location-null",cb.accepted340_object.state==="UNBOUND_NO_CURRENT_CARRIER_MEMBER_OBSERVED"&&Object.entries(cb.accepted340_object).filter(([k])=>k!=="state").every(([,v])=>v===null));
 ok("future-guard-before-intake",has(h,'spec["skeleton"]["actual_parent_authority_bound"] is True','require_future_parent_ready(self.spec)\n        token = os.environ.get("GH_TOKEN", "")')&&h.indexOf("require_future_parent_ready(spec)",h.indexOf("def source_preflight"))<h.indexOf("workspace, tmp =",h.indexOf("def source_preflight")));
 ok("literal-complete-A0-producer",eq(ident(old("host")),s.producer_reference.host)&&eq(ident(old("selector")),s.producer_reference.selector)&&eq(ident(old("spec")),s.producer_reference.spec)&&eq(ident(old("workflow")),s.producer_reference.inactive_workflow)&&same(s.producer_reference.source_files,bs.source_files)&&same(history.historical340_parent,bs.parent));
 ok("13-producer-source-records",s.producer_reference.source_files.length===9&&s.producer_reference.exact_source_gate_files===13&&has(h,'len(producer_rows) == 13','source["source_records"] == producer_rows'));
 ok("exact-fixed-A0-layout",p.output_prefix==="p196-a0-core14-retry-future-six-evidence/"&&p.manifest_member==="p196-a0-core14-retry-future-six-companion/selection.json"&&p.extra_exact_parent_provenance.length===2&&p.preserved_parent_current_prefixes.length===5);
 ok("whole-member-bijection",has(h,'set(members) == set(rows) | {p["manifest_member"]}','set(rows) == {prefix+name for name in selected} | {binding_name}','sum(v.file_size for v in members.values()) == p["total_uncompressed_bytes"]','len(original_files) == binding["copied_files"] == manifest["primary_payload_files"]'));
 ok("all-selected-bytes-authenticated",has(h,'for name in sorted(rows):','self.stream_member(archive, members[name], rows[name], destination)','else snapshot / safe_relative(name)'));
 ok("oldcompact-is-local-only",s.compact_parent.artifact.id===17951617177&&s.forbidden_artifact_ids.includes(17951617177)&&s.forbidden_artifact_ids.includes(17961220286)&&has(h,'compact_record["sha256"] == compact_authority["sha256"]','whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"])'));
 ok("one-current-intake",h.includes("class RemainingFiveHost(h.RemainingFourHost)")&&h.includes("path = self.acquire(token)")&&!h.includes("urllib.request")&&!h.includes("requests.get")&&s.counts.compact_archive_endpoint_requests===1&&s.counts.historical_archive_requests===0);
 ok("all-old340-current-evidence",has(h,'original340_current = {name:r for name,r in earlier_files.items()','== set(preserved340)','expected_record(original_files[member],record,"unchanged original340 current "+name)','prior_manifest["files"][prior["output_prefix"]+name]'));
 ok("actual340-object-exact",history.object.bytes===7346752&&history.object.computed_git_blob==="a0f9489199e3d01d86f79616db1fadb7b2676c3b"&&history.object.sha256==="68d75463ff0f7643277538a78cf18d208298425b6b5e476b53a0acfabb2bda61");
 ok("all-five340-originals",same(Object.keys(history.originals),["attempt","failed_process","compile","replay","audit"])&&has(h,'for name, expected in history["originals"].items():','expected_record(original_files[expected["member"]],projected(expected),"accepted340 raw "+name)'));
 ok("live-object-before-binding",has(h,'self.accepted340_record = file_record(object_path,history["object"]["bytes"],tick=self.remaining)','and self.accepted340_location is not None and self.accepted340_record is not None','state="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER"','carrier_custody_review=self.spec["parent"]["root_custody_review"]'));
 ok("same-component-binding-contract",has(h,'state="ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED340_FOR_FIVE_FRESH"','accepted340_object=accepted','self.component.check_binding(binding, self.scope)','gate = self.component.OriginalRemainingFive(','job_name=self.spec["workflow"]["job_key"]'));
 ok("A0-zero-installed-object",s.strict_input_selection.A0_objects_installed===0&&has(h,'"A0_new_objects_installed_into_remaining5": 0','"A0_native_objects_installed_into_remaining5": 0'));
 ok("genuine-A0-success-or-failure",has(h,'require(result["status"] == contract["failure_status"] and result["failure"] is not None','attempt is not None and acceptance is not None','type(p[present]) is bool','p[record] is None and p[status] is None'));
 ok("two-field-archive-three-field-members",has(h,'original_files[excluded]["bytes"] == prior["artifact"]["bytes"]','original_files[excluded]["sha256"] == prior["artifact"]["sha256"]','expected_record(rows[prefix+name], original_files[name], "primary selection "+name)'));
 const auth=h.slice(h.indexOf("    def authenticate_future_a0"),h.indexOf("    def actual_component_binding"));
 for(const [v,obj]of [["p",p],["history",history],["ref",s.producer_reference],["lim",s.limits]]){
  const re=new RegExp("\\b"+v+"\\[\"([^\"]+)\"\\]","g"),keys=[...new Set([...auth.matchAll(re)].map(m=>m[1]))];
  ok("actual-auth-literal-keys:"+v,keys.every(k=>Object.prototype.hasOwnProperty.call(obj,k)));
 }
 for(const [n,code]of [["host",h],["selector",sel]]){
  const accesses=[...code.matchAll(/\bspec\["([^"]+)"\](?:\["([^"]+)"\])?(?:\["([^"]+)"\])?/g)];
  ok("literal-spec-paths:"+n,accesses.every(m=>{let v=s;for(const k of m.slice(1).filter(Boolean)){if(v===null||typeof v!=="object"||!(k in v))return false;v=v[k];}return true;}));
 }
 ok("actual-producer-keys-exist",["whole_future_six_verified","six_native_objects_installed_into_A0","future_six_complete_byte_authority_validated","observed_a0_acceptance","observed_future_six_validation","six_endpoint_credit","failed336_objects_installed_into_A0"].every(k=>old("host").includes('"'+k+'"')));
 ok("actual-selector-keys-exist",["preserved_parent_manifest_and_binding","parent_current_evidence_records","whole_direct_parent_current_prefixes","original_parent_six","excluded_whole_future_six_record","original_parent_observed_outcome"].every(k=>old("selector").includes('"'+k+'"')));
 ok("A0-component-source-reference",eq(ident(input.producer_component.body),input.producer_component.record)&&input.producer_component.record.computed_git_blob==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"&&has(input.producer_component.body,s.parent_native_contract.attempt_schema,s.parent_native_contract.acceptance_schema));
 ok("owned-input-native-paths",s.paths.parent_snapshot==="parentA0"&&s.paths.child_work_directory===scope.work_directory&&s.paths.materialized_input_directory===scope.paths.input_directory&&s.paths.runtime_directory===scope.paths.runtime_directory);
 ok("preserve-original-failure-custody",has(h,'gate.close_receipt(failure)','gate.protected_inputs[str(binding_path)]','"receipts/component-preparation-failure.json"','"FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"','"native_acceptance_claimed_by_collector": False'));
 ok("two-external-binding-frames",same(s.output_raw_contract.host_binding_export,s.host_binding_export)&&s.host_binding_export.prefix==="REMAINING5_HOST_BINDING"&&s.host_binding_export.first_transfer_id===8500000000&&s.host_binding_export.chunk_raw_bytes===12288&&s.host_binding_export.chunk_base64_bytes===16384&&has(h,'cfg["prefix"] == "REMAINING5_HOST_BINDING"','cfg["first_transfer_id"] == 8500000000'));
 ok("106-native-originals-separate",s.output_raw_contract.native_success_raw_files===106&&10+15*6+6===106&&s.output_raw_contract.external_host_binding_files===2&&s.output_raw_contract.native_extra_required.every(n=>c.includes('self.export("required", "'+n+'")')));
 ok("both-compiler-observations",has(c,'self.observed_compiler("before-native")','self.observed_compiler("after-native")'));
 ok("whole-parent-snapshot-companion",has(sel,'name.startswith(parent_prefix)','== set(expected_parent)','host.expected_record(files[name], record, "unchanged full parent snapshot "+name)','"preserved_parent_snapshot_records":expected_parent'));
 ok("companion-no-copy-no-original-endpoint",has(sel,'spec["paths"]["archive"] not in selected_names','not any(name.startswith("input/")','"copies":0,"hardlinks":0,"provider_requests":0,"native_processes":0')&&!sel.includes("shutil.")&&!sel.includes("os.link("));
 ok("companion-full-byte-authentication",has(sel,'host.file_record(path,files[name]["bytes"],tick=remaining)','host.expected_record(record,files[name],"companion original member "+name)','host.expected_record(again,binding_record,"whole original primary binding")'));
 ok("companion-retains340-provenance",has(sel,'expected_parent = {parent_prefix+name:record for name,record in parent_rows.items() if name != prior_compact}','"accepted340_object_member":root_prefix+object_member','"accepted340_root_admission":history["root_admission"]'));
 ok("companion-no-success-relabel",has(sel,'"HOST_FAILED; retained original receipts do not override that outcome"','"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"','"native_acceptance_claimed_by_selector":False'));
 ok("bounded-whole-omission",has(sel,"MAX_SELECTED_BYTES = 1610612736","MAX_FILES = 1024","MAX_WALL_SECONDS = 240","total+len(raw) <= MAX_SELECTED_BYTES",'"OMITTED_NO_PARTIAL_COMPANION_SELECTION"','step_outputs({"selected":"false"})'));
 ok("finite-optional-job-budget",sel.includes("3600-job_elapsed >= MAX_WALL_SECONDS+300+60")&&wf.match(/timeout-minutes: 5/g).length===2&&wf.match(/continue-on-error: true/g).length===2);
 ok("branch-and-ownpath-only",has(wf,"paths:\n      - "+s.workflow.active_path,"- "+s.branch,"cancel-in-progress: false","fetch-depth: 2","persist-credentials: false"));
 ok("two-activation-paths",has(h,'changed == {w["active_path"]: "A", w["activation_path"]: "M"}','active == inactive and active_record == inactive_record')&&a.workflow_path===s.workflow.active_path);
 ok("whole-source-sparse-closure",s.source_files.every(r=>r.path.startsWith(s.component.directory+"/")||r.path.startsWith(s.workflow.packet_directory+"/"))&&has(wf,"/"+s.component.directory+"/","/"+s.workflow.packet_directory+"/"));
 ok("strict-source-gate-before-token",wf.indexOf(" preflight")<wf.indexOf("GH_TOKEN:")&&has(wf,"ulimit -v 8388608",'LEAN_NUM_THREADS: "1"'));
 ok("always-full-hidden-custody",has(wf,"id: collect\n        if: always()","id: primary\n        if: always()")&&wf.match(/include-hidden-files: true/g).length===2);
 ok("optional-after-primary-success",has(wf,"steps.primary.outcome == 'success'","steps.compact.outputs.selected == 'true'","original18-remaining5-a0-compact-"));
 ok("real-host-AST-gates-no-local-execution",has(h,'ast.parse(own_raw.decode("utf-8")','ast.parse(selector_raw.decode("utf-8")','if path.suffix == ".py":')&&input.authoring.python_execution===0);
 ok("no-old-suite-or-observed-fixture",input.authoring.previous_suites===0&&input.authoring.observed_future_success_fixture===null&&input.authoring.actual_verifier_execution===0&&input.authoring.native===0&&input.authoring.providers===0&&input.authoring.refs===0&&input.prior_source_peer.rerun===false);
 return {schema:"p196-remaining5-future-a0-host-source-checks-v1",status:"PASS_SOURCE_ONLY_FUTURE_PARENT_UNBOUND",checks:checks.length,results:checks,
  selected:Object.fromEntries(Object.entries(input.selected).map(([k,v])=>[k,v.record])),
  inverse:{pairs:15,changed_pairs:5,unchanged_pairs:10,stages,positions:stages},native_scope:tuple,
  restoration:"25/60 -> 28/71 -> 29/74 -> 29/84 -> 34/89",native_raw_success_files:106,external_binding_files:2,
  old_suites_executed:0,python_AST_execution:0,native_execution:0,provider_requests:0,ref_mutations:0,actual_success_claimed:false,future_parent_bound:false};
}
