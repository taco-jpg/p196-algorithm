function verifyStdOnlyRuntimeCompanionHostSource(I,U) {
"use strict";
const checks=[];
const ck=(pass,label)=>{checks.push({label,pass:!!pass});if(!pass)throw Object.assign(Error(label),{checks});};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
const body=r=>{ck(r&&I.pool[r.body_ref],"Complete source locator "+(r&&r.path));return I.pool[r.body_ref].body;};
const role=(rs,n)=>{const a=rs.filter(r=>r.role===n);ck(a.length===1,"Unique "+n);return a[0];};
const H=body(role(I.runtime,"new_host")),S=JSON.parse(body(role(I.runtime,"new_spec")));
const W=body(role(I.runtime,"new_inactive_workflow")),A=JSON.parse(body(role(I.runtime,"new_inactive_activation")));
const V=JSON.parse(body(I.inverse)),N=JSON.parse(body(I.runtime.find(r=>r.path===S.component.directory+"/scope.json")));
const PH=body(role(I.donors,"host_donor")),PS=JSON.parse(body(role(I.donors,"producer_spec")));
const PW=body(role(I.donors,"producer_workflow")),SEL=body(role(I.donors,"producer_selector"));
const O=JSON.parse(body(role(I.auxiliary,"literal50_plus_current_binding")));
const C=JSON.parse(body(role(I.auxiliary,"source_contract"))),AT=JSON.parse(body(role(I.auxiliary,"unbound_authority_template")));
const SM=Object.fromEntries(I.runtime.map(r=>[r.path,I.pool[r.body_ref].record]));
const has=(s,l)=>ck(H.includes(s),l);
ck(I.schema==="p196-std-only-runtime-companion-complete-source-input-v1"&&I.source_only===true,"Inactive complete source input");
ck(eq(id(I.utility.body),I.utility.record)&&I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact inherited byte utility");
for(const [k,r] of Object.entries(I.pool))ck(eq(id(r.body),r.record)&&r.record.computed_git_blob===k,"Whole complete body "+k);
ck(I.runtime.length===15&&new Set(I.runtime.map(r=>r.path)).size===15,"Exact15 runtime paths");
ck(I.runtime.filter(r=>r.role==="unchanged_native").length===9&&I.runtime.filter(r=>r.role==="literal_helper_copy").length===2,"Nine unchanged native bodies plus two copied literal helpers");
for(const r of S.source_files)ck(eq(SM[r.path],{bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob}),"Source path pin "+r.path);
ck(S.source_files.length===11,"Eleven supplied source paths");
for(const [name,pin] of [["std_only_local13.py","4fcc9a5c62f093f18576470d8976c6d3e1d5690f"],["scope.json","3c6049d2ba22d772a3fc49fd86c7fff87ce538bf"],["run-binding.inactive.json","654ab56f841c248bcbadb6b305f66c3466e625e4"]])ck(SM[S.component.directory+"/"+name].computed_git_blob===pin,"Literal native "+name);
ck(SM[S.transport.path].computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&SM[S.runtime_helper.path].computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","Literal transport and exact runtime helper");
ck(eq(S.runtime,N.runtime)&&eq(S.native_limits,N.limits)&&eq(S.native_group_caps,N.native_group_caps)&&eq(S.native_prior_debits,N.native_prior_debits),"Exact native runtime and finite controls");
ck(eq(N.infrastructure,[])&&eq(N.accepted_dependencies,[])&&eq(N.parent_context,[]),"Zero accepted project dependencies");
ck(N.counts.new_targets===2&&N.counts.new_endpoints===9&&N.counts.new_arguments===6&&N.counts.native_stages===6&&N.counts.compiler_observations===2,"Two targets full9 six arguments six native stages");
ck(eq(N.targets.map(r=>r.imports),[["Std"],[N.targets[0].module]]),"Std-only and same-cohort import edge");
ck(eq(N.targets.map(t=>t.full_statements.map(r=>r.explicit_arguments)),[[0,1,0,0,1],[4,0,0,0]]),"Literal full endpoint arities");
ck(eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&N.native_prior_debits.wall_seconds===0&&N.native_prior_debits.cpu_seconds===0,"Finite1200 cumulative native group prior0");
ck(N.limits.virtual_memory_bytes===8589934592&&N.limits.threads===1&&N.limits.per_audit_wall_seconds===60&&N.limits.cleanup_wall_seconds===3,"Unchanged8GiB one-thread audit60 cleanup3");
ck(eq(S.component.native_counts,N.counts),"Exact component scope counts");
for(const r of N.fixed_input_files){const m=S.component.source_input_map.find(x=>x.input_path===r.path);ck(m&&m.record.computed_git_blob===r.git_blob&&SM[m.repository_path].computed_git_blob===r.git_blob,"Literal source/audit input "+r.path);}
ck(S.component.source_input_map.length===4,"Only four new text inputs");
ck(S.paths.inputs_directory===N.paths.input_directory&&S.paths.runtime_directory===N.paths.runtime_directory&&S.paths.child_work_directory===N.work_directory,"Exact owned component paths");
ck(new Set([S.paths.output_directory,S.paths.inputs_directory,S.paths.runtime_directory,S.paths.child_work_directory]).size===4,"Separate owned output/input/runtime/native roots");
ck(S.state==="INACTIVE_UNBOUND_FUTURE_SELECTED_RUNTIME_COMPANION"&&A.state==="INACTIVE_SOURCE_ONLY","Current source inactive");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact_name","manifest_record","primary_binding_record","primary_payload_files","root_runtime_authority_record","observed_selection"])ck(S.parent[k]===null,"Parent unknown NULL "+k);
for(const k of ["artifact","primary_artifact"])ck(Object.values(S.parent[k]).every(x=>x===null),"Unknown artifact "+k);
for(const [k,v] of Object.entries(S.future))ck(v===null,"Future current NULL "+k);
for(const k of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])ck(A[k]===null,"Inactive binding NULL "+k);
ck(Object.keys(A).length===15&&A.controller_git_blob===id(H).computed_git_blob&&A.spec_git_blob===id(body(role(I.runtime,"new_spec"))).computed_git_blob&&A.workflow_git_blob===id(W).computed_git_blob,"Inactive exact15 field pin joins");
has('SPEC_GIT = "'+A.spec_git_blob+'"',"Host exact spec pin");
ck(W.includes(A.controller_git_blob)&&W.includes(A.spec_git_blob),"Workflow exact source pins");
ck(S.parent.selection_required&&S.parent.native_admission_required===false&&S.parent.project_objects_to_install===0&&S.parent.regular_files===3,"Only selected runtime custody accepted");
ck(AT.state==="UNBOUND_TEMPLATE_NOT_AUTHORITY"&&Object.values(AT.producer_execution).every(x=>x===null)&&AT.original_log_record===null,"Unbound original authority template");
ck(Object.keys(AT.originals).sort().join("|")==="artifacts|primary_custody_marker|selector_marker|terminal_jobs"&&Object.values(AT.originals).every(r=>r.body===null&&r.record===null),"Four explicit missing genuine observations");
ck(I.authority_current_body===null&&I.authority_expected_path===S.parent.root_runtime_authority_file,"Authority body not fabricated");
for(const x of ['value["state"] == "ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY"','complete_record(value["original_log_record"]','expected_record(identity(body), row["record"], name)','object_pairs_hook=unique','authority_path not in records','validate_root_authority(spec, authority_raw)','require(len(records) == 15'])has(x,"Root source authority guard "+x);
for(const title of ["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"])ck(H.includes(title)&&PW.includes(title),"Producer actual upload step "+title);
for(const x of ['rows[0]["conclusion"] == "success"','row["expired"] is False','row["workflow_run"]["head_sha"] == p["source_commit"]','p["terminal_conclusion"] in ("success", "failure")'])has(x,"Terminal custody qualification "+x);
for(const [k,b] of [["host",PH],["spec",body(role(I.donors,"producer_spec"))],["workflow",PW],["selector",SEL]])ck(eq(S.producer[k],id(b)),"Complete literal producer "+k);
const pm=Object.fromEntries(PS.source_files.map(r=>[r.path,{bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob}]));
pm[PS.workflow.controller_path]=id(PH);pm[PS.workflow.spec_path]=id(body(role(I.donors,"producer_spec")));pm[PS.workflow.inactive_path]=id(PW);
pm[PS.parent.root_custody_review_file]=PS.parent.root_custody_review_record;pm[PS.parent.independent_custody_review_file]=PS.parent.independent_custody_review_record;
ck(Object.keys(pm).length===17&&eq(pm,S.producer.source_records),"Exact17 source snapshots reconstruct from selected producer");
ck(eq(S.producer.current_parent_descriptor,PS.parent.artifact)&&eq(S.producer.scope,PS.counts),"Producer current369 ancestry and full93 scope remain historical");
for(const x of ['member = "source/"+relative.replace("/","__")','expected_record(files[member],expected','b["current_full34_parent_artifact"] == producer["current_parent_descriptor"]','b["optional_companion_selected"] is False'])has(x,"Complete primary/source join "+x);
ck(S.parent.archive_prefix===""&&S.producer.compact_member==="retained/compact320.zip"&&S.producer.binding_member==="primary-artifact-bindings.original.json"&&S.producer.selection_member==="selection.json","Exactly three fixed companion member paths");
has('set(members) == wanted and len(members) == 3',"Exact three-file companion closure");
for(const k of ["schema","status","source_commit","run_id","attempt","workflow_name","job_key","primary_artifact_id","primary_artifact_sha256","primary_binding_record","selector_record","files","payload_files","complete_artifact_regular_files","payload_bytes","archive_manifest_member","archive_prefix","selection_wall_limit_seconds","selection_byte_limit","provider_requests","native_processes","native_admission","new_mathematical_credit","whole_primary_unchanged","partial_primary_claimed"])ck(SEL.includes('"'+k+'"')&&H.includes('m["'+k+'"]'),"Selected producer constructor/access "+k);

const tokens=[
['self.stream_member(archive,compact_info,producer["compact_record"])',"Whole compact authentication"],
['h.TimedSeekReader(compact_stream,producer["compact_record"]["bytes"],self.remaining)',"Bounded compact view"],
['self.archive_record,"whole companion after virtual runtime selection"',"Whole companion recheck after selection"],
['self.archive_record,"whole original companion after native close"',"Whole companion recheck after native"],
['set(members) == set(rows)|{p["selection_member"]}',"Complete compact member bijection"],
['len(members) == p["archive_files"] == 212',"Exact212 regular members"],
['p["selected_files"] == selection["file_count"] == 211',"Exact211 payloads"],
['set(relative_rows) == selected_names',"Exact primary-selected roots"],
['total+len(raw) <= self.spec["limits"]["compact_expanded_bytes"]',"Whole compact size accounting"],
['for relative, expected in sorted(relative_rows.items()):',"All payloads visited"],
['self.stream_member(archive,members[prefix+relative],projected(expected),destination)',"All payloads hashed"],
['destination = self.out/self.spec["paths"]["runtime_zip"] if relative == p["runtime_member"] else None',"Only runtime archive materialized"],
['runtime_expected["sha256"] == self.spec["runtime"]["zip_sha256"]',"Approved R95 SHA"],
['self.runtime_archive_record == runtime_expected',"Exact runtime member identity"],
['object.__new__(r95.RuntimeBootstrap)',"Literal runtime adapter"],
['adapter.extract_runtime(runtime_path)',"Literal runtime extractor"],
['adapter.counts = {"runtime_archive_endpoint_request_attempts":0}',"Zero runtime endpoint"],
['self.g.runtime_inventory(self.scope,self.runtime,True)',"Complete4672 inventory"],
['"lean_record":runtime_records[self.scope["runtime"]["lean_relative_path"]]',"Actual compiler authority"],
['"checker_record":runtime_records[self.scope["runtime"]["checker_relative_path"]]',"Actual checker authority"],
['"schema":"p196-std-only-local13-root-runtime-validation-v1"',"Native authority schema"],
['"state":"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME"',"Positive runtime authority after validation"],
['"project_objects_supplied":0',"Zero project objects"],
['"provider_requests_by_component":0',"Zero component requests"],
['"runtime_inventory_regular_files":4672',"Exact runtime regular count"],
['"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME_INPUT"',"Runtime authority binding state"],
['self.component.check_binding(self.scope,binding)',"Literal current binding validation"],
['native_pin(self.runtime_authority_record)',"Proper native Git projection"],
['gate.protected_inputs[str(path)] = self.g.file_record(path,limit)',"Whole carrier/source protection"],
['gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}',"Empty initial native project context"],
['self.component.StdOnlyLocalThirteen(self.scope,self.scope_raw,binding,raw)',"Selected native constructor"],
['gate.run()',"One literal native run"],
['gate.close_receipt(failure)',"Complete native original close"],
['set(gate.exporter.completed) == expected_raw',"Exact exported member set"],
['not gate.exporter.missing_members',"No missing success originals"],
['len(expected_raw) == 50',"Exact native50"],
['self.spec["limits"]["overall_host_wall_seconds"]-elapsed',"Finite total host time"],
['self.spec["limits"]["prepare_wall_seconds"]-elapsed',"Finite preparation time"],
['p["artifact"]["id"] != p["primary_artifact"]["id"]',"Primary cannot replace companion"],
['17786433755,17951617177,17951910982',"Historical endpoints forbidden"],
['"ONE_CURRENT_ORIGINAL_BINDING_EXPORTED" if len(files) == 1',"Distinct current binding"],
['"native_raw_members_added": 0',"Correct current raw-members field"],
['"missing_originals_synthesized": 0',"No original reconstruction"],
['os.rename(path,target)',"Single custody relocation"],
['"retained_in_output":True',"Diagnostic bytes retained"],
['"PARTIAL_OUTPUT_INVENTORY"',"Honest partial custody"],
['"fallback_upload_paths":fallback',"Relocation fallback preserved"],
['"native_acceptance_claimed_by_collector":False',"Custody-only collector"],
['"expanded_runtime_upload_required":False',"Runtime ZIP preserved without expanded tree"]];
for(const [t,l] of tokens)has(t,l);
ck(S.compact320.whole_record.bytes===622486777&&S.compact320.whole_record.computed_git_blob==="23b23a543042e4c1725fe5554f66bb1b58b9f63f"&&S.compact320.whole_record.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3","Whole immutable compact identity");
for(const a of ["adapter.spec","adapter.runtime","adapter.scope","adapter.g","adapter.archive_record","adapter.out","adapter.counts","adapter.remaining","adapter.event"])has(a,"Runtime adapter attribute "+a);
ck(!H.includes("adapter.acquire(")&&!H.includes("r95.main(")&&!H.includes("self.component.CompactInput(")&&!H.includes("install_parent"),"No old acquisition or project restoration");
ck(N.runtime.regular_file_count===4672&&N.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&N.runtime.zip_sha256==="5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8","Complete R95 identities");
ck(S.limits.prepare_wall_seconds===1800&&S.limits.overall_host_wall_seconds===3300&&S.limits.collection_wall_seconds===300&&S.limits.download_wall_seconds===600,"Finite outer time caps");
ck(S.limits.minimum_free_bytes_before_intake===12884901888&&S.limits.parent_max_archive_bytes===1073741824&&S.limits.runtime_total_file_bytes===8589934592&&S.limits.collection_total_bytes===4294967296,"Concrete disk/runtime/output bounds");
ck(H.indexOf('shutil.disk_usage(self.tmp).free')<H.indexOf("self.current_job(token)")&&H.indexOf("self.current_job(token)")<H.indexOf("path = self.acquire(token)"),"Capacity and current metadata precede intake");
ck((H.match(/self\.acquire\(token\)/g)||[]).length===1&&!H.includes("urllib.request")&&!H.includes("requests.get("),"One inherited acquisition entry");
ck((H.match(/^h = verified_module/gm)||[]).length===1&&(H.match(/^r95 = verified_module/gm)||[]).length===1&&!H.includes('"oldest_audit356_transport"')&&!H.includes('"foundation93_custody_transport"'),"No redundant donor bootstraps");
ck(H.includes('class StdRuntimeHost(h.RemainingFourHost)')&&!H.includes("super().__init__("),"Historical initializer excluded");
const cfg=S.host_binding_export;
ck(cfg.members.length===1&&cfg.members[0]==="receipts/current-component-binding.json"&&cfg.prefix==="STD9_HOST_BINDING"&&cfg.first_transfer_id===9000000000,"Distinct one-binding framing");
ck(cfg.maximum_files===1&&cfg.total_original_bytes===1048576&&cfg.console_bytes===2097152&&cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20,"Finite binding export bounds");
has('cfg["schema"] == "'+cfg.schema+'"',"Binding exporter exact schema");
has('cfg["receipt"] == "'+cfg.receipt+'"',"Binding exporter exact receipt");
ck(!H.includes('"native31_members_added"'),"No stale strict-only report field");
ck(H.indexOf('events = sorted((out/"receipts")')<H.indexOf("for directory,dirs,names in os.walk(out"),"Counters read before full inventory");
ck(!H.includes("shutil.copytree")&&!H.includes("shutil.rmtree"),"No duplicate history tree or destructive retirement");
ck(W.includes("branches:\n      - "+S.branch)&&W.includes("paths:\n      - "+S.workflow.active_path)&&!W.includes("workflow_dispatch:"),"Own-path isolated push trigger");
ck(W.includes("persist-credentials: false")&&W.includes("fetch-depth: 2")&&W.includes("/"+S.component.directory+"/")&&W.includes("/"+S.workflow.packet_directory+"/"),"Exact sparse source closure");
ck(W.includes("ulimit -v 8388608")&&W.includes("3300s python")&&W.includes("include-hidden-files: true")&&W.includes("compression-level: 0"),"Finite process fence and hidden original upload");
ck((W.match(/if: always\(\)/g)||[]).length===2&&(W.match(/uses: actions\/upload-artifact@v4/g)||[]).length===1,"Always collect and one primary upload");
ck(!W.includes("elan")&&!W.includes("runtime_companion.py")&&!W.includes("download-artifact"),"No alternate runtime build/intake/selector");
ck(W.includes(S.paths.output_directory)&&W.includes(S.paths.child_work_directory)&&W.includes(S.paths.inputs_directory)&&!W.includes("$"+"{{ runner.temp }}/"+S.paths.runtime_directory),"Three short custody roots omit expanded runtime");
const no=JSON.parse(body(role(I.donors,"literal_native_output")));
ck(O.native_success_count===50&&O.native_success_originals.length===50&&new Set(O.native_success_originals).size===50&&eq(O.native_success_originals,no.success_native_originals),"Full literal native50 set");
ck(O.runtime_authority_is_in_native50===true&&O.separate_current_binding.maximum_files===1&&O.optional_companion===false,"Single host binding outside native50");
ck(Object.values(O.future).every(v=>v===null)&&C.unknowns.current_companion===null,"No invented output records or counts");
ck(C.retained_custody.whole_current_companion_once&&C.retained_custody.no_destructive_retirement&&C.retained_custody.compact_original_location.includes(":: retained/compact320.zip"),"Complete compact original retained for later custody");
ck(V.pairs.length===15&&V.construction_segments.length===4&&V.counts.unchanged_native_pairs===9&&V.counts.new_runtime_files===6,"Complete15 runtime pairs and4 construction pairs");
for(const p of V.pairs){ck(I.pool[p.after_ref]&&I.runtime.some(r=>r.path===p.path&&r.body_ref===p.after_ref),"Inverse runtime "+p.path);if(p.before_ref!==null)ck(p.before_ref===p.after_ref,"Literal unchanged native "+p.path);}
let positions=0;for(const s of V.construction_segments){let b=I.pool[s.before_ref].body;const original=b;for(const e of s.edits){ck(b.slice(e.offset,e.offset+e.removed.length)===e.removed,"Forward positioned span "+positions);b=b.slice(0,e.offset)+e.inserted+b.slice(e.offset+e.removed.length);positions++;}ck(b===I.pool[s.after_ref].body,"Complete forward "+s.label);for(const e of [...s.edits].reverse()){ck(b.slice(e.offset,e.offset+e.inserted.length)===e.inserted,"Reverse positioned span "+s.label);b=b.slice(0,e.offset)+e.removed+b.slice(e.offset+e.inserted.length);}ck(b===original,"Complete reverse "+s.label);}
ck(positions===14&&V.counts.construction_edit_positions===14,"Exact14 construction positions");
ck(V.host_assembly.parts.map((r,i)=>I.pool[r].body+V.host_assembly.separator_after_parts[i]).join("")===H,"Full source assembly closure");
function lexical(s){const stack=[];let i=0;while(i<s.length){const c=s[i];if(c==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(c==="'"||c==='"'){const q=s.slice(i,i+3)===c.repeat(3)?c.repeat(3):c;let j=i+q.length,done=false;while(j<s.length){if(s[j]==="\\"){j+=2;continue;}if(s.slice(j,j+q.length)===q){j+=q.length;done=true;break;}j++;}if(!done)return false;i=j;continue;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const k=")]}".indexOf(c);if(stack.pop()!=="([{"[k])return false;}i++;}return stack.length===0;}
ck(lexical(H),"Python string/bracket lexical closure only");
const classBody=H.slice(H.indexOf("class StdRuntimeHost("),H.indexOf("\ndef export_original_component_binding("));
const defs=[...classBody.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(x=>x[1]);ck(new Set(defs).size===defs.length,"Unique class methods");
const calls=[...classBody.matchAll(/\bself\.([A-Za-z_][A-Za-z0-9_]*)\(/g)].map(x=>x[1]);const methods=new Set([...defs,"current_job","acquire","zip_members","read_member","stream_member"]);ck(calls.every(x=>methods.has(x)),"Direct self calls resolve to own or literal inherited methods");
ck(I.existing_reviews.all_reexecuted===false&&Object.values(I.operations).every(x=>x===0),"No old suites/native/fixture/provider/archive/LOG/ref execution");
return {schema:"p196-std-only-runtime-companion-host-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE",checks_passed:checks.length,checks,selected:{host:id(H),spec:id(body(role(I.runtime,"new_spec"))),workflow:id(W),activation:id(body(role(I.runtime,"new_inactive_activation")))},counts:S.counts,future_companion:null,current_native:null,operations:I.operations,qualification:"Pure JS whole-source byte/inverse/contract checks. Lexical closure is not an executed Python AST check. No actual/synthetic native output, provider archive or ref operation."};
}
