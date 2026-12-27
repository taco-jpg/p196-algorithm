"use strict";
function verifyRemainingFiveImmediateA0HostPeer(input,U){
 const rows=[],ok=(label,value)=>{if(!value)throw Error(label);rows.push({label,status:"PASS"});};
 const ident=body=>U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const eqpin=(a,b)=>equal(pin(a),pin(b));
 const has=(text,...parts)=>parts.every(s=>text.includes(s));
 const parse=(entry,label)=>{ok(label+" exact body",eqpin(ident(entry.body),entry.record));return JSON.parse(entry.body);};
 const index=parse(input.author_index,"author index"),a=parse(input.author_input,"complete author input");
 const authored=parse(input.author_checks,"author result");
 ok("author verifier exact",eqpin(ident(input.author_verifier.body),input.author_verifier.record));
 ok("fixed index",input.author_index.record.computed_git_blob==="b5c9474714539501b281adc6c1ccdda6d665350b");
 ok("author222 one exact reproduction",authored.checks===222&&input.author_reproduction.invocations===1&&input.author_reproduction.byte_exact===true&&input.author_reproduction.raw===input.author_checks.body&&eqpin(input.author_reproduction.identity,input.author_checks.record));
 const inv=a.inverse,pairs=Object.fromEntries(inv.pairs.map(p=>[p.name,p])),pool=inv.source_pool;
 const body=(name,side="after")=>pool[pairs[name][side].body_ref].body;
 ok("complete 15 pairs and 76 positions",inv.pairs.length===15&&inv.stage_count===76&&inv.position_count===76&&inv.changed_pairs===5&&inv.unchanged_pairs===10);
 for(const [git,row]of Object.entries(pool))ok("whole source "+git,eqpin(ident(row.body),row.record)&&row.record.computed_git_blob===git);
 let spans=0;
 for(const p of inv.pairs){
   let t=body(p.name,"before");
   for(const e of p.stages){if(e.offset_units!=="UTF16"||t.slice(e.offset,e.offset+e.before.length)!==e.before)throw Error("forward span "+p.name);t=t.slice(0,e.offset)+e.after+t.slice(e.offset+e.before.length);spans++;}
   ok("forward inverse pair "+p.name,t===body(p.name));
   for(const e of [...p.stages].reverse()){if(t.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("reverse span "+p.name);t=t.slice(0,e.offset)+e.before+t.slice(e.offset+e.after.length);}
   ok("reverse inverse pair "+p.name,t===body(p.name,"before"));
 }
 ok("exact positioned count",spans===76);
 const h=body("host"),s=JSON.parse(body("spec")),sel=body("selector"),wf=body("workflow"),activation=JSON.parse(body("activation")),component=body("component-controller"),scope=JSON.parse(body("component-scope")),template=JSON.parse(body("component-binding"));
 const extract=(start,end)=>{const n=h.indexOf(start),m=h.indexOf(end,n+start.length);if(n<0||m<n)throw Error("missing function boundaries");return h.slice(n,m);};
 const ready=extract("def require_future_parent_ready(","def validate_remaining5_input_contract(");
 const auth=extract("    def authenticate_future_a0(","    def actual_component_binding(");
 const bind=extract("    def actual_component_binding(","    def execute_component(");
 const execute=extract("    def execute_component(","    def run(self):");
 const run=extract("    def run(self):","    def close(self, failure):");
 const exporter=extract("def export_original_component_bindings(","def collect(");
 const collect=extract("def collect(","def main():");
 for(const name of ["host","spec","selector","workflow","activation"]){
   ok("selected body "+name,eqpin(ident(body(name)),a.selected[name].record)&&index.publication.some(r=>r.path===a.selected[name].path&&eqpin(r.record,a.selected[name].record)));
 }
 ok("selected host frozen",ident(h).computed_git_blob==="af65df013da24236608c9a354c5d98b85b14e20d");
 ok("selected spec frozen",ident(body("spec")).computed_git_blob==="56f586758f50ab8ed75aae76fad025b67d790acc");
 ok("host spec pin",h.includes('SPEC_GIT = "'+ident(body("spec")).computed_git_blob+'"'));
 ok("selector host pin",sel.includes("HOST = "+JSON.stringify(ident(h))));
 ok("activation exact pins",activation.controller_git_blob===ident(h).computed_git_blob&&activation.spec_git_blob===ident(body("spec")).computed_git_blob&&activation.selector_git_blob===ident(sel).computed_git_blob&&activation.workflow_git_blob===ident(wf).computed_git_blob);
 ok("future current NULL",Object.values(s.future).every(v=>v===null)&&activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null&&activation.parent_artifact_id===null);
 ok("future parent NULL",s.skeleton.actual_parent_authority_bound===false&&Object.values(s.parent.artifact).every(v=>v===null)&&s.parent.manifest_record===null&&s.parent.primary_binding_record===null&&s.parent.source_commit===null&&s.parent.run_id===null&&s.parent.job_id===null&&s.parent.observed_host_status===null);
 ok("NULL gate before current metadata",has(run,'require_future_parent_ready(self.spec)','self.current_job(token)','path = self.acquire(token)','self.authenticate_future_a0(path)','self.execute_component()')&&run.indexOf("require_future_parent_ready")<run.indexOf("self.current_job"));
 ok("NULL gate in source preflight",h.indexOf("require_future_parent_ready(spec)",h.indexOf("def source_preflight"))<h.indexOf("workspace, tmp =",h.indexOf("def source_preflight")));
 ok("only one current route",run.match(/self\.acquire\(/g).length===1&&run.match(/self\.authenticate_future_a0\(/g).length===1&&!run.includes("next18"));
 ok("fixed immediate A0 manifest",s.parent.expected_manifest_schema==="p196-a0-core14-retry-future-six-compact-companion-v1"&&s.parent.manifest_member==="p196-a0-core14-retry-future-six-companion/selection.json"&&s.parent.output_prefix==="p196-a0-core14-retry-future-six-evidence/");
 ok("fixed immediate A0 producer source equality",has(ready,'("actual_selector_record", "selector")','("actual_producer_controller_record", "host")','("actual_producer_spec_record", "spec")','("actual_producer_workflow_record", "inactive_workflow")','expected_record(p[actual], ref[known]'));
 ok("outer downloaded ZIP is the A0 manifest authority",has(auth,'with zipfile.ZipFile(path, "r") as archive:','p["manifest_member"]','p["expected_manifest_schema"]','all(manifest[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))'));
 ok("no implemented next18 reader",!h.includes("def authenticate_next18")&&!h.includes("def authenticate_successor")&&!Object.keys(s).some(k=>/next18|successor/.test(k)));
 ok("later route limitation explicit",input.review_scope.later_route_implemented===false&&input.review_scope.disposition.includes("distinct reviewed outer-custody adapter"));
 for(const name of ["host","spec"]){
   const entry=input.actual346_held_producer[name==="host"?"host_source":"host_spec"];
   ok("actual346 held producer "+name,eqpin(ident(entry.body),entry.record)&&entry.body===body(name,"before"));
 }
 ok("literal parent producer snapshots",s.producer_reference.host.computed_git_blob===ident(body("host","before")).computed_git_blob&&s.producer_reference.spec.computed_git_blob===ident(body("spec","before")).computed_git_blob&&s.producer_reference.selector.computed_git_blob===ident(body("selector","before")).computed_git_blob&&s.producer_reference.inactive_workflow.computed_git_blob===ident(body("workflow","before")).computed_git_blob);
 ok("complete current source50",s.source_files.length===50&&new Set(s.source_files.map(r=>r.path)).size===50&&a.component_runtime_inputs.length===49);
 ok("complete producer source13",s.producer_reference.source_files.length===9&&s.producer_reference.exact_source_gate_files===13&&has(auth,'len(producer_rows) == 13','source["source_records"] == producer_rows'));
 ok("whole current archive and complete map required",has(auth,'expected_counts = {"current_job_metadata_requests":1, "parent_archive_endpoint_requests":1,','"parent_storage_transfers":1}','self.counts == expected_counts','set(members) == set(rows) | {p["manifest_member"]}'));
 ok("all selected raw bytes copied with identity",has(auth,"self.stream_member(","expected_record(","all_selected_parent_bytes_preserved"));
 ok("exact two original340 provenance rows",s.parent.extra_exact_parent_provenance.length===2&&has(auth,'p["extra_exact_parent_provenance"]','p["preserved_parent_current_prefixes"]'));
 ok("actual A0 primary field agrees with producer",has(auth,'binding["six_native_objects_installed_into_A0"] == 0')&&body("host","before").includes('"six_native_objects_installed_into_A0": 0'));
 ok("accepted340 precise source object audit",s.accepted340_carriage.source.computed_git_blob==="a63f57e5fe6cc91504f798c7355f8694eda0cbcc"&&s.accepted340_carriage.audit.computed_git_blob==="f10b110e03dd714ed923dbb10030ff052b52de32"&&s.accepted340_carriage.object.computed_git_blob==="a0f9489199e3d01d86f79616db1fadb7b2676c3b");
 ok("accepted340 successful old triple preserved",Object.keys(s.accepted340_carriage.originals).length===5&&has(auth,'history["originals"]','history["object"]','self.accepted340_location'));
 ok("accepted340 not a current new target",!scope.targets.some(r=>r.module===scope.accepted340.module)&&s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.accepted_dependency_audits===0);
 ok("literal reviewed component",ident(component).computed_git_blob==="e0e2726211c0956b150783fb0be7c4f4be921af5"&&body("component-controller")===body("component-controller","before")&&ident(body("component-scope")).computed_git_blob==="0443ff1f0d43c83211cfbd82ba036d055be08e51");
 ok("all ten component helper pairs unchanged",inv.pairs.filter(p=>p.unchanged).length===10&&inv.pairs.filter(p=>p.unchanged).every(p=>p.stages.length===0&&body(p.name)===body(p.name,"before")));
 ok("5 modules 7 endpoints 96 arguments 15 stages",s.counts.new_source_compiles===5&&s.counts.new_object_replays===5&&s.counts.new_full_audits===5&&s.counts.new_full_endpoints===7&&s.counts.explicit_arguments===96&&s.counts.native_stages===15);
 ok("strict context restoration",s.counts.base_objects===25&&s.counts.base_context_files===60&&s.counts.parent_objects===29&&s.counts.parent_context_files===74&&s.counts.initial_context_files===84&&s.counts.final_objects===34&&s.counts.final_context_files===89);
 ok("same prior costs 221/202 and cap1200",equal(s.component.prior_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202})&&equal(s.component.prior_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.component.prior_budget.original329_doublecounted===false&&s.component.prior_budget.accepted_prefix_cost_refunded===false);
 ok("A0 outside strict native context",s.strict_input_selection.A0_objects_installed===0&&has(bind,'RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_BUILD_FIVE_NEW')&&has(h,'"A0_new_objects_installed_into_remaining5": 0'));
 ok("bound prefix requires complete byte authentication",has(bind,'self.future_a0_authenticated is True','self.accepted340_location is not None','ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER','expected_record(self.accepted340_record'));
 ok("exact root and materialized binding bytes retained",has(bind,'receipts/current-component-binding.json','new_bytes(path, raw, self.out, readonly=True)')&&has(execute,'receipts/materialized-component-binding.json','binding.root.original.json','original_binding_raw'));
 ok("only runtime paths modified in effective binding",has(execute,'binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),','whole_current_carrier_custody=str(prepared.archive))'));
 ok("current input protection before native",has(execute,'pre-native source ','gate.protected_inputs[str(path)] = protected','gate.protected_inputs[str(binding_path)]','gate.run()'));
 ok("both original bindings separately exported",equal(s.host_binding_export.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&s.host_binding_export.prefix==="REMAINING5_HOST_BINDING"&&s.host_binding_export.maximum_files===2);
 ok("original bindings finite byte and time caps",s.host_binding_export.per_file_bytes===1048576&&s.host_binding_export.total_original_bytes===2097152&&s.host_binding_export.console_bytes===4194304&&s.host_binding_export.chunk_raw_bytes===12288&&s.host_binding_export.chunk_base64_bytes===16384&&s.host_binding_export.wall_seconds===20);
 ok("missing bindings never synthesized",has(exporter,'missing.append(member)','continue','file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)','identity(raw) == record','"missing_originals_synthesized": 0'));
 ok("native106 separate binding2",s.output_raw_contract.native_success_raw_files===106&&s.output_raw_contract.external_host_binding_files===2&&s.host_binding_export.native_raw_members_added===0);
 ok("whole custody always preserves failure",has(collect,'UNVERIFIED_DIAGNOSTIC_BYTES','PARTIAL_OUTPUT_INVENTORY','whole_future_a0_verified','all available files remain uploaded')&&wf.includes("if: always()"));
 ok("same single request lineage",has(collect,'"parent_storage_transfers"','"historical_archive_endpoint_requests": 0','"collector_provider_requests": 0')&&s.counts.historical_archive_requests===0);
 ok("complete companion after primary success",has(sel,'PRIMARY_UPLOAD_OUTCOME','== "success"','binding["status"] == "COMPLETE_OUTPUT_INVENTORY"','files[name]','host.file_record'));
 ok("companion complete parent snapshot bijection",has(sel,'set(expected_parent)','unchanged full parent snapshot','preserved_parent_snapshot_records','exclude_all_other_primary_members'));
 ok("companion excludes whole carrier and input",has(sel,'spec["paths"]["archive"] not in selected_names','not any(name.startswith("input/")','parent_recursive_history_in_companion":False'));
 ok("bounded subsequent companion",has(sel,"MAX_SELECTED_BYTES = 1610612736","MAX_FILES = 1024","MAX_WALL_SECONDS = 240","3600-job_elapsed >= MAX_WALL_SECONDS+300+60","omit rather than truncate"));
 ok("selector keeps success/failure qualification",has(sel,'"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"','"HOST_FAILED; retained original receipts do not override that outcome"','"native_acceptance_claimed_by_selector":False'));
 ok("workflow read-only no parallel original",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("cancel-in-progress: false")&&wf.includes("include-hidden-files: true"));
 ok("authoring disclosure and no old suites",input.review_scope.source_authorship_disclosure.includes("authored earlier A0")&&Object.values(input.review_scope.operations).every(v=>v===0));
 return {schema:"p196-remaining5-immediate-a0-host-independent-source-checks-v1",
 status:"PASS_FROZEN_IMMEDIATE_A0_SOURCE_ONLY_NEXT18_ROUTE_NOT_IMPLEMENTED",
 checks:rows.length,results:rows,
 selected:index.selected_runtime,author222_reproduction:"EXACT_ONCE_ALREADY_RECORDED",
 route:{immediate_frozen_A0_companion:true,future_next18_outer_carrier:false,ready_for_planned_post_next18_activation:false,old_A0_endpoint_reopening_authorized:false},
 native_scope:{modules:5,endpoints:7,arguments:96,stages:15,raw_native_files:106,separate_bindings:2},
 preservation:{accepted340_recompile:0,accepted340_replay:0,accepted340_audit:0,prior_wall:221,prior_CPU:202,group_cap:1200},
 operations:input.review_scope.operations,qualification:input.review_scope.disposition};
}
