function checkA0Consumer25RuntimeHostSource(I,U){
"use strict";
const checks=[],V=I.inverse,P=V.pool;
function norm(x){if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object"){const y={};for(const k of Object.keys(x).sort())y[k]=norm(x[k]);return y;}return x;}
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const pin=x=>({bytes:x.bytes,sha256:x.sha256,computed_git_blob:x.computed_git_blob??x.git_blob});
function ok(n,v){if(!v)throw Error(n);checks.push({name:n,pass:true});}
const b=k=>{if(typeof P[k]?.body!=="string")throw Error("Missing body "+k);return P[k].body;},o=k=>JSON.parse(b(k));
for(const[k,r]of Object.entries(P))ok("Whole pool "+k,eq(U.rawIdentity(U.utf8Encode(r.body,33554432)),r.record)&&r.record.computed_git_blob===k);
for(const p of V.pairs){let x=p.before_ref===null?"":b(p.before_ref);for(const[j,s]of p.stages.entries()){
ok(p.role+" before "+j,s.before_ref===null?x==="":x===b(s.before_ref));const before=x;
for(const e of s.spans){ok(p.role+" forward",Number.isInteger(e.offset)&&e.offset>=0&&x.slice(e.offset,e.offset+e.before.length)===e.before);x=x.slice(0,e.offset)+e.after+x.slice(e.offset+e.before.length);}
ok(p.role+" after "+j,x===b(s.after_ref));let y=x;
for(const e of [...s.spans].reverse()){ok(p.role+" reverse",y.slice(e.offset,e.offset+e.after.length)===e.after);y=y.slice(0,e.offset)+e.before+y.slice(e.offset+e.after.length);}
ok(p.role+" complete reverse",y===before);}ok(p.role+" final",x===b(p.after_ref));}
ok("12pairs15stages15positions",V.pairs.length===12&&V.stage_count===15&&V.position_count===15);
ok("Selected references",eq(I.selected,V.selected)&&eq(I.fixed,V.fixed));
const S=o(I.selected.spec),H=b(I.selected.host),W=b(I.selected.workflow),A=o(I.selected.inactive),API=o(I.selected.api);
const N=o(I.fixed.native_scope),NA=o(I.fixed.native_api),NO=o(I.fixed.native_output_contract),M=o(I.fixed.materializer_spec),DM=o(I.fixed.data_manifest),PS=o(I.fixed.producer_spec);
ok("Frozen b5958/27536",I.fixed.native_controller==="b5958bebc2cab6a3dc424e3c3837adc16b37759c"&&I.fixed.native_scope==="27536e0efefdad42b9f2862750c263f943280f0e");
ok("Frozen4528/5078",I.fixed.materializer==="4528be60d6555cf03316c17a4a8407a9e44404aa"&&I.fixed.materializer_spec==="507822e9205f849e1109403f23163b3f1fe8907f");
ok("Inactive complete implementation",S.implementation_complete===true&&S.state==="INACTIVE_SOURCE_ONLY_FUTURE177_RUNTIME_COMPACT_UNBOUND"&&A.state==="INACTIVE_SOURCE_ONLY");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt","artifact","creation_record","inner_archive_record","compact_binding_record","primary_binding_record","primary_payload_files","runtime_retirement_record","runtime_adoption_record","independent_runtime_review_record","authority_record","archive_requests_before_current_host"])ok("Parent "+k+" NULL",S.parent[k]===null);
ok("Current NULL",Object.values(S.future).every(x=>x===null)&&API.execution===null&&API.physical_parent===null&&API.native_admission===null);
ok("Pending authority source NULL",S.pending_source_files.length===1&&S.pending_source_files[0].record===null&&S.pending_source_files[0].path===S.parent.authority_file);
ok("Inactive activation NULL",A.parent_artifact_id===null&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null);
ok("Selected pins",A.controller_git_blob===I.selected.host&&A.spec_git_blob===I.selected.spec&&A.workflow_git_blob===I.selected.workflow&&eq(API.selected,{controller:P[I.selected.host].record,spec:P[I.selected.spec].record,workflow:P[I.selected.workflow].record,inactive:P[I.selected.inactive].record}));
ok("Host spec pin",H.includes('SPEC_GIT = "'+I.selected.spec+'"'));
ok("Workflow pins and two-parent source read",W.includes(I.selected.host)&&W.includes(I.selected.spec)&&W.includes("fetch-depth: 2")&&W.includes("persist-credentials: false"));

ok("Source47/preflight50/runtime51",S.source_file_count===47&&S.source_preflight_count===50&&S.source_files.length===47&&API.source_closure.runtime_files===51&&new Set(S.source_files.map(r=>r.path)).size===47);
const partMap=Object.fromEntries(DM.parts.map(p=>[S.data.directory+"/"+p.file,p.text]));
for(const r of S.source_files)ok("Source/DATA identity "+r.path,P[r.computed_git_blob]?eq(pin(r),P[r.computed_git_blob].record):!!partMap[r.path]&&eq(pin(r),pin(partMap[r.path])));
ok("Existing DATA parts not decoded",I.static_data_closure.part_bodies_not_duplicated_or_decoded_by_source_review===true&&I.static_data_closure.part_bodies_reused_from_existing23_file_delivery===true);
ok("Exact23 DATA",DM.part_count===23&&DM.parts.length===23&&DM.raw_chunk_size===524288&&eq(DM.parts,S.data.parts)&&eq(pin(DM.source),S.data.selected38_archive));
let offset=0;for(const[i,p]of DM.parts.entries()){ok("Part"+i,p.index===i&&p.offset===offset&&p.file==="EXACT38_PART_"+String(i).padStart(3,"0")+".json"&&p.raw.bytes>0&&p.raw.bytes<=524288);offset+=p.raw.bytes;}
ok("Whole11815226",offset===11815226&&DM.source.bytes===11815226);
const material=Object.fromEntries(Object.entries(M.exact_output_files).map(([k,v])=>[k,pin(v)]));
ok("Materializer116",Object.keys(material).length===116&&eq(material,Object.fromEntries(Object.entries(S.data.exact_prevalidation_files).map(([k,v])=>[k,pin(v)]))));
const context=Object.fromEntries(Object.entries(N.accepted_context).map(([k,v])=>["context/"+k,pin(v)])),sides=Object.fromEntries(Object.entries(N.accepted_sidecar_custody).map(([k,v])=>["sidecars/"+k,pin(v)]));
ok("78context38sidecars117direct",N.direct_input_count===117&&N.direct_input_paths.length===117&&Object.keys(context).length===78&&Object.keys(sides).length===38&&eq({...context,...sides},material));
for(const[n,p]of Object.entries(context))ok("Context "+n,eq(p,material[n])&&(n.endsWith(".lean")||n.endsWith(".olean"))&&!n.endsWith(".ilean"));
for(const[n,p]of Object.entries(sides))ok("Sidecar "+n,eq(p,material[n])&&n.startsWith("sidecars/")&&n.endsWith(".ilean"));
ok("39pairs",N.accepted_pairs.length===39&&Object.keys(context).filter(x=>x.endsWith(".olean")).length===39&&Object.keys(context).filter(x=>x.endsWith(".lean")).length===39);
ok("Ray selected exact",I.fixed.ray_source==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&I.fixed.ray_transport==="7b8514ec10a4ed8524a6db3c955cee106999e5b4"&&pin(N.accepted_context["P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.olean"]).computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f");
ok("No177 project installation",S.parent.current_native_credit_from177===0&&S.output.new177_objects_installed===0&&S.parent.all_parent_project_objects_installed===0);
ok("Native API literal",eq(S.runtime,N.runtime)&&eq(S.component.native_limits,N.limits)&&eq(S.component.stage_order,N.stage_order)&&eq(S.component.host_validation,N.host_input_validation));
ok("Original finite limits",N.limits.aggregate_active_seconds===180&&N.limits.sampled_rss_bytes===3221225472&&N.limits.virtual_memory_bytes===8589934592&&N.limits.cleanup_wall_seconds===5);
ok("No extra native calls",N.extra_native_processes===0&&N.compiler_version_processes===0&&N.support_calls===0&&N.history_calls===0&&S.component.compiler_version_calls===0);
ok("Compile audit replay",eq(N.stage_order.map(x=>x.kind),["compile","audit","replay"])&&eq(N.stage_order.map(x=>x.name),["01_compile_consumer","02_full13_full12_audit","03_default_official_replay"]));
ok("Full13/full12 exact namespace",N.targets.length===1&&eq(N.targets[0].audit_example_arities,[13,12])&&N.targets[0].primary_explicit_arguments===25&&N.targets[0].namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion");
ok("Native24",NO.success_original_count===24&&NO.success_originals.length===24&&eq(S.native_success_members,NO.success_originals.map(x=>x.member))&&new Set(S.native_success_members).size===24);
ok("Zero compiler observations",S.native_success_members.every(x=>!x.includes("compiler-before")&&!x.includes("compiler-after")));
ok("22binding22validation",S.component.binding_keys.length===22&&eq(S.component.binding_keys,NA.binding_keys)&&S.component.host_validation.required_fields.length===22&&eq(S.component.host_validation,NA.host_input_validation));
ok("22 external keys",API.native_external_expected_fields.length===22&&new Set(API.native_external_expected_fields).size===22&&API.native_external_expected_fields.includes("physical_transport_expected")&&API.native_external_expected_fields.includes("host_input_validation_original"));
ok("Three materialization fields",eq(Object.keys(API.materialization_paths).sort(),["custody_files","input_root","runtime_root"]));
const ps=Object.fromEntries(PS.source_files.map(r=>[r.path,pin(r)]));ps[PS.workflow.controller_path]=P[I.fixed.producer_host].record;ps[PS.workflow.spec_path]=P[I.fixed.producer_spec].record;ps[PS.workflow.inactive_path]=P[I.fixed.producer_workflow].record;
ok("Exact47 producer source rows",S.producer.source_record_count===47&&Object.keys(S.producer.source_records).length===47&&eq(ps,S.producer.source_records)&&eq(PS.reusable_compact,S.producer.compact_policy));
ok("Producer flattened source writer",b(I.fixed.producer_host).includes('relative.replace("/","__")'));
ok("Current source path projection",API.output.source_snapshot_projection==="source/<exact repository-relative path>");

const fragments=[
["First entry guard",'def source_preflight(s, raw):\n    require_parent(s)\n'],
["Bound-only execution state",'s["state"] == "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"'],
["Authority path closure",'p["authority_file"] in rows and rows[p["authority_file"]] == pin(p["authority_record"])'],
["Unbound source blocks",'require(not s["pending_source_files"]'],
["Both native Root roles",'\"root_source_review\":self.source[\"root_host_review\"],\n                   \"current_host_source_review\":self.source[\"root_host_review\"]'],
["Validation same Root role",'"root_host_source_review":self.source["root_host_review"]'],
["Physical wrapper binding",'"physical_transport_record":native_pin(self.archive_record)'],
["Producer snapshots exact flattening",'member = "source/"+name.replace("/","__")'],
["Current snapshots exact paths",'new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)'],
["Wrapper two complete files",'set(members) == {cfg["archive_file"],cfg["creation_file"]}'],
["Creation only rejected",'creation["created"] is True and creation["usable_compact"] is True'],
["Inner complete identity before view",'self.stream_member(outer,members[cfg["archive_file"]],pin(p["inner_archive_record"]))'],
["Inner seekable view",'h.TimedSeekReader(stream,pin(p["inner_archive_record"])["bytes"],self.prepare_remaining)'],
["Inner exact bijection",'set(inner_members) == {prefix+name for name in files} | {binding_name}'],
["Every member authenticated",'for name,expected in sorted(files.items()):'],
["Only R95 extracted",'destination = self.out/s["paths"]["runtime_zip"] if name == runtime_name else None'],
["All selected primary provenance",'match(record,primary["files"][name],"compact-to-primary "+name)'],
["Wrapper full reauthentication",'"whole runtime artifact after complete inner authentication"'],
["Parent runtime retired",'retirement["retired"] is True'],
["Canonical DATA base64",'base64.b64encode(raw).decode("ascii") == value["payload_base64"]'],
["Whole DATA Git/SHA",'match({"bytes":total,"sha256":sha.hexdigest(),"computed_git_blob":gh.hexdigest()}'],
["Literal materializer entry",'self.materializer.materialize(args) == 0'],
["DATA receipt leaves runtime false",'receipt["runtime_authentication"] is False and receipt["host_input_validation_created"] is False'],
["Exact116 membership",'require(exact_files(self.inputs) == set(expected)'],
["117th authority output",'self.inputs/"authority/host-input-validation.json"'],
["Exact117 direct inputs",'exact_files(self.inputs) == set(self.scope["direct_input_paths"])'],
["Whole approved runtime manifest",'hashlib.sha256(raw).hexdigest() == rt["manifest_sha256"]'],
["Actual measured manifest storage",'required = expanded+tar_bytes+s["limits"]["nonarchive_bytes"]+s["limits"]["post_manifest_safety_reserve_bytes"]'],
["Observed free-space gate",'require(free >= required'],
["Literal runtime extractor",'adapter = object.__new__(r95.RuntimeBootstrap)'],
["No runtime provider",'adapter.counts = {"runtime_archive_endpoint_request_attempts":0}'],
["Complete runtime byte rehash",'self.g.runtime_inventory(self.scope,self.runtime,full=True)'],
["Exact original core bytes",'match(records[core["relative_path"]],core,"exact original runtime core "+core["role"])'],
["Native binding follows117th",'self.input_validation_record is not None and self.runtime_manifest_record is not None'],
["Native24 exact exported set",'set(gate.raw_exporter.completed) == set(self.spec["native_success_members"])'],
["Native finally close",'gate.close_receipt(failure)'],
["Whole custody after native",'"immutable original custody after native close"'],
["Retirement waits actual close",'if host.get("component_closed") is not True:'],
["Retirement complete leaf equality",'observed == leaves|extra'],
["Owned runtime only removed",'shutil.rmtree(runtime)'],
["Retained runtime rehash",'"Retained original R95 after scratch retirement"'],
["Partial custody honest",'"PARTIAL_DIAGNOSTIC_CUSTODY_NO_ACCEPTANCE"'],
["Missing counters NULL",'counts,host,host_record = None,None,None']
];
for(const[n,x]of fragments)ok("Source interface: "+n,H.includes(x));
const start=H.indexOf("    def materialize_exact39(self):"),end=H.indexOf("    def prepare_component_binding(self):",start);
ok("Seven whole custody originals",start>0&&end>start&&(H.slice(start,end).match(/"role":"/g)||[]).length===7);
const runStart=H.indexOf("    def run(self):"),runEnd=H.indexOf("    def close(self,failure):",runStart),run=H.slice(runStart,runEnd);
const seq=["self.current_job(token)","self.acquire(token)","self.authenticate_parent()","self.materialize_runtime()","self.materialize_exact39()","self.execute_component()"];
ok("Acquisition then exact preparation",seq.every((x,i)=>run.includes(x)&&(i===0||run.indexOf(seq[i-1])<run.indexOf(x))));
ok("Only one new native class/run call",(H.match(/self\.component\.A0TwelfthGrowingConsumer25\(/g)||[]).length===1&&(H.match(/gate\.run\(\)/g)||[]).length===1);
ok("Three literal runtime cores",S.runtime.required_original_core.length===3&&eq(S.runtime.required_original_core,NA.runtime_input.original_core));
ok("Native24 separate host2",S.host_binding_export.maximum_files===2&&S.host_binding_export.native_raw_members_added===0&&S.host_binding_export.members.every(x=>!S.native_success_members.includes(x)));
ok("Host frame bounds",S.host_binding_export.first_transfer_id===10000000000&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384&&S.host_binding_export.per_file_bytes===1048576&&S.host_binding_export.total_original_bytes===2097152&&S.host_binding_export.wall_seconds===20);
ok("All original custody retained",S.output.whole_current_runtime_carrier_preserved&&S.output.exact38_data_archive_preserved&&S.output.exact_ray_transport_preserved&&S.output.exact_r95_zip_preserved&&S.output.accepted_sidecars_preserved_separately);
ok("No source/actual/native invocation claimed",I.old_gate_invocations===0&&I.current_native_calls===0&&I.current_provider_requests===0&&I.current_actual===null&&V.python_executions===0&&V.actual_fixture_invocations===0);
ok("Authorship disclosure",I.authority_disclosure.host_author===true&&I.authority_disclosure.prior_native_component_author===true&&I.authority_disclosure.no_claim_of_independent_authorship===true);
return{schema:"p196-a0-consumer25-future177-runtime-host-source-checks-v1",status:"PASS_SOURCE_INTEGRATION_ONLY_FUTURE_PARENT_UNBOUND",selected:API.selected,counts:{modules:1,endpoints:2,arguments:25,stages:3,native_originals:24,host_originals:2,accepted_pairs:39,context_files:78,sidecars:38,direct_files:117},current_parent:null,python_executions:0,native_invocations:0,actual_fixture_invocations:0,old_gate_replays:0,checks,check_count:checks.length};
}
