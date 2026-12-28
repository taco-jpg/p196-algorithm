function verifyFoundation222HostFunctionalSource(input,U) {
"use strict";
const checks=[];
function ok(v,label){checks.push({name:label,pass:!!v});if(!v)throw Error("Independent source check failed: "+label);}
const eq=(a,b)=>U.equalLosslessValues(a,b);
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
function wrap(w,label){ok(!!w&&typeof w.body==="string"&&!!w.record,label+" complete bytes");U.assertIdentity(id(w.body),w.record,label);ok(true,label+" bytes/Git/SHA");return w.body;}
function obj(w,label){return JSON.parse(wrap(w,label));}
function norm(r){if(r.git_blob!==undefined&&r.computed_git_blob!==undefined)ok(r.git_blob===r.computed_git_blob,"nonconflicting input identity aliases");return {bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
function same(a,b,label){ok(eq(a,b),label);}
function has(s,t,label){ok(s.includes(t),label);}
function order(s,a,b,label){const x=s.indexOf(a),y=s.indexOf(b);ok(x>=0&&y>x,label);}
function block(text,name){const lines=text.split("\n");const j=lines.findIndex(l=>new RegExp("^\\s*def "+name+"\\(").test(l));ok(j>=0,"complete function "+name);const n=lines[j].match(/^ */)[0].length;let k=j+1;for(;k<lines.length;k++){const line=lines[k];if(line.trim()&&!line.trim().startsWith("#")&&line.match(/^ */)[0].length<=n)break;}return lines.slice(j,k).join("\n");}
function quotedKeys(s){return [...s.matchAll(/"([a-zA-Z_]\w*)"\s*:/g)].map(m=>m[1]);}
ok(input.schema==="p196-foundation222-host-independent-complete-source-input-v1","independent complete source schema");
const I=obj(input.source_input,"complete author source input"),E=input.evidence;
ok(E.schema==="p196-foundation222-host-independent-source-supplement-v1","complete supplemental provenance");
const index=obj(E.author_index,"sole final author index"),review=obj(E.author_review,"author source review"),
 authorResult=obj(E.author_result,"saved author result"),history=obj(E.author_history,"saved author attempts"),
 oldPeerIndex=obj(E.reused_native_peer_index,"closed native peer index"),
 oldPeer=obj(E.reused_native_peer_review,"closed native source peer"),
 bounded=obj(E.bounded_producer_note,"bounded producer reader/writer note");
const expected={host:"4829e3de9e233abc58fea54e15ffe42285feb25d",spec:"5cf27dd712a732e370df10ca323753267cc5960f",
 workflow:"f433216cdbeece9feb0e3c6b0f5df81e21327b34",inactive:"827b1c905283368ca843f5352a06547e51ed4aee",
 api:"a4ade429e6081e979783c88ae393c3d0323efa7c",native_controller:"50067bd6c35de6beadc3ed04a071ecc75c6b1fe6",
 native_scope:"bf0975316d0cfc0959c9e832cc52e64a631d9669",native_inactive:"c71a4696ffdc502f3244fb5736539d478ae2ab1b",
 donor_host:"2b01ae2396676ca6f81cbc0a60082faaf27a068f",donor_spec:"9b06559b4d7b416fe9bf0c6257565ff791900e95",
 utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"};
ok(Object.keys(I.body_pool).length===72,"all72 whole selected/history bodies");
for(const [git,w] of Object.entries(I.body_pool)){ok(w.record.computed_git_blob===git,"pool key "+git);wrap(w,"pool "+git);}
for(const [role,git] of Object.entries(expected))same(I.roles[role],git,"immutable "+role);
const pool=I.body_pool;
function text(role){const w=pool[I.roles[role]];ok(!!w,"whole selected role "+role);return w.body;}
const H=text("host"),S=JSON.parse(text("spec")),W=text("workflow"),B=JSON.parse(text("inactive")),A=JSON.parse(text("api")),
 N=JSON.parse(text("native_scope")),NA=JSON.parse(text("native_api")),NB=JSON.parse(text("native_inactive")),
 NC=text("native_controller"),P=text("donor_host"),PS=JSON.parse(text("donor_spec")),AT=JSON.parse(text("authority_template"));
for(const role of ["host","spec","workflow","inactive","api"])same(index.selected[role],pool[I.roles[role]].record,"sole index selected "+role);
same(A.selected,{host:index.selected.host,spec:index.selected.spec,workflow:index.selected.workflow,inactive:index.selected.inactive},"API selected quartet");
ok(I.current_parent_observations===null&&I.current_execution===null,"author input has no fabricated parent/current observations");
same(Object.values(I.operations),Array(Object.keys(I.operations).length).fill(0),"author input operations remain zero");
ok(Object.values(E.operations).every(x=>x===0),"no author, historical, actual, fixture, decoder, Python or provider replay");
same(E.pending.parent_observations,null,"independent parent observations NULL");
same(E.pending.current_execution,null,"independent current execution NULL");
ok(history.attempts.length===2&&history.attempts[0].status==="SOURCE_CHECK_FAILED"&&history.attempts[1].status==="PASS"&&history.attempts[1].checks===573,
 "preserve original failed canonical-path gate and final573 once");
same(index.source_gate.result,E.author_result.record,"saved author result provenance without invocation");
ok(review.focused_source_gate.selected_checker_invocations===1&&review.focused_source_gate.prior_failed_source_checker_invocations===1,
 "author invocation history remains explicit");
same(index.runtime_files,34,"selected34 runtime files");same(index.source_preflight_files,33,"selected33 preflight files");same(index.supplied_source_files,30,"selected30 supplied files");
ok(index.publication_files===75&&index.publication_rows.length===74,"literal74 publication rows plus sole index");
ok(new Set(index.publication_rows.map(x=>x.path)).size===74,"unique author publication paths");
const inv={...I.inverse_template,body_pool:pool},inverseRaw=JSON.stringify(inv,null,2)+"\n";
U.assertIdentity(id(inverseRaw),I.inverse_record,"complete literal inverse");ok(true,"whole inverse bytes preserved");
ok(inv.pairs.length===35&&inv.pair_count===35&&inv.stage_count===31&&inv.position_count===31,"inverse35pairs31stages31positions");
let stages=0,positions=0;
for(const pair of inv.pairs){
 let prior=pair.before,cur=prior===null?"":pool[prior].body;
 for(const stage of pair.stages){
  stages++;same(stage.before,prior,"inverse connected "+pair.id+"/"+stage.label);
  let forward=cur;
  for(const p of [...stage.positions].sort((a,b)=>b.offset-a.offset)){
   positions++;ok(Number.isInteger(p.offset)&&p.offset>=0&&p.offset+p.before.length<=forward.length,"inverse bounded position "+pair.id+"/"+stage.label);
   ok(forward.slice(p.offset,p.offset+p.before.length)===p.before,"inverse exact before span "+pair.id+"/"+stage.label);
   forward=forward.slice(0,p.offset)+p.after+forward.slice(p.offset+p.before.length);
  }
  same(forward,pool[stage.after].body,"inverse complete forward body "+pair.id+"/"+stage.label);
  let backward=forward;
  for(const p of [...stage.positions].sort((a,b)=>b.offset-a.offset)){
   ok(backward.slice(p.offset,p.offset+p.after.length)===p.after,"inverse exact after span "+pair.id+"/"+stage.label);
   backward=backward.slice(0,p.offset)+p.before+backward.slice(p.offset+p.after.length);
  }
  same(backward,cur,"inverse complete backward body "+pair.id+"/"+stage.label);cur=forward;prior=stage.after;
 }
 same(prior,pair.after,"inverse final identity "+pair.id);same(cur,pool[pair.after].body,"inverse literal selected body "+pair.id);
}
same([stages,positions],[31,31],"all complete inverse transitions visited once");


const sameKeys=(a,b,label)=>same([...a].sort(),[...b].sort(),label);
const sources=new Map(S.source_files.map(r=>[r.path,norm(r)]));
same(I.source_rows,S.source_files,"complete source rows match selected specification");
ok(sources.size===30&&S.source_file_count===30&&S.source_preflight_count===33&&S.source_runtime_file_count===34,"exact30/33/34 closure");
for(const [path,record] of sources){ok(path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/")&&!path.split("/").includes(".."),"canonical repository source "+path);same(record,pool[record.computed_git_blob].record,"whole source selected "+path);}
const runtime=new Map(sources);
for(const [path,role] of [[S.workflow.controller_path,"host"],[S.workflow.spec_path,"spec"],[S.workflow.inactive_path,"workflow"],[S.workflow.activation_path,"inactive"]]){
 ok(!runtime.has(path),"disjoint selected runtime "+role);runtime.set(path,pool[I.roles[role]].record);
}
ok(runtime.size===34,"runtime union34 exact files");
for(const [path,record] of runtime){const row=index.publication_rows.find(r=>r.path===path);ok(!!row,"runtime publication path "+path);same(norm(row),record,"runtime whole publication identity "+path);}
same(S.component.controller,pool[I.roles.native_controller].record,"literal selected native controller");
same(S.component.scope,pool[I.roles.native_scope].record,"literal selected native scope");
same(S.component.inactive_binding,pool[I.roles.native_inactive].record,"literal selected native inactive");
same(S.component.api_record,pool[I.roles.native_api].record,"literal selected native API");
same(S.component.native_source_review_record,pool[I.roles.native_author_review].record,"literal native author authority");
for(const row of N.helpers.concat(N.authority_files)){const path=S.component.directory+"/"+row.path;ok(sources.has(path),"canonical helper/authority source "+path);same(sources.get(path),norm(row.record),"exact helper/authority bytes "+path);}
for(const t of N.targets)for(const role of ["source","audit"]){const path=S.component.directory+"/"+t[role].path;ok(sources.has(path),"canonical selected text "+path);same(sources.get(path),norm(t[role]),"literal selected text bytes "+path);}
ok(S.component.source_input_map.length===4,"exact four new source/audit texts");
sameKeys(S.component.source_input_map.map(r=>r.component_path),N.targets.flatMap(t=>[t.source.path,t.audit.path]),"four source/audit path closure");
same(S.runtime,PS.runtime,"parent/child same exact R95 runtime contract");same(S.runtime,N.runtime,"native exact R95 contract");
same(S.runtime_archive_record,norm(N.exact_runtime_zip_record),"native original runtime archive identity");
same(S.foundation.context,N.foundation_context,"only accepted Foundation pair matches native");
same(S.foundation.context,PS.foundation.context,"compact donor same Foundation pair");
same(S.native_limits,N.limits,"all literal finite native limits retained");
same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"native effective group1200");
same(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0},"no inherited native debit");
same(N.prior_native_costs,S.native_prior_debits,"native prior0 join");same(N.native_group_caps,S.native_group_caps,"native finite group join");
same(N.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]],"closed nine full interfaces222 arguments");
ok(N.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"]))&&N.infrastructure.length===0,"two literal Foundation-only modules");
same(NA.counts,N.counts,"native API/count exact join");same(S.component.native_counts,N.counts,"host native count exact join");
same(S.counts,{new_modules:2,full_endpoints:9,explicit_arguments:222,native_stages:6,compiler_observations:2,success_native_originals:49,
 retained_parent_objects:1,retained_parent_context_files:2,initial_objects:1,initial_context_files:6,final_objects:3,final_context_files:8,
 direct_input_files:3,accepted_dependency_native_runs:0,other_parent_project_objects:0,older_archive_extractions:0,current_carrier_requests:1,historical_endpoint_requests:0},"exact new cohort and1/2→1/6→3/8");
same(S.producer.compact,PS.reusable_compact,"literal compact writer policy");
const producerSources=Object.fromEntries(PS.source_files.map(r=>[r.path,norm(r)]));
Object.assign(producerSources,{[PS.workflow.controller_path]:pool[I.roles.donor_host].record,[PS.workflow.spec_path]:pool[I.roles.donor_spec].record,[PS.workflow.inactive_path]:pool[I.roles.donor_workflow].record});
same(producerSources,S.producer.source_records,"all47 complete parent source identities");
ok(Object.keys(producerSources).length===47,"complete47 parent-source rows");
same(S.producer.workflow,PS.workflow,"literal parent workflow contract");
same(S.producer.native_controller,PS.component.controller,"parent native controller provenance");
same(S.producer.native_scope,PS.component.scope,"parent native scope provenance");same(S.producer.native_counts,PS.counts,"parent native counts retained only as custody");
same(S.state,"INACTIVE_SOURCE_ONLY_REUSABLE177_AUTHORITY_UNBOUND","inactive unbound spec");
ok(S.root_authority_source_pending===true&&S.component_source_files_pending===false,"unknown parent authority cannot pass source gate");
for(const [key,value] of Object.entries(S.parent)){
 if(["runtime_authority_file","runtime_authority_template_record","archive_body_held","compact_binding_body_held","creation_body_held","native_acceptance_required"].includes(key))continue;
 same(value,null,"unobserved parent field "+key);
}
for(const key of ["archive_body_held","compact_binding_body_held","creation_body_held","native_acceptance_required"])same(S.parent[key],false,"no fabricated held/native parent "+key);
ok(Object.values(S.future).every(v=>v===null),"future spec current fields NULL");
ok(Object.values(AT.execution).every(v=>v===null)&&AT.status===null,"authority execution/status NULL");
for(const key of ["compact_artifact","primary_artifact","creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","compact_marker_observation","root_custody_review_record","original_job_log_record","terminal_jobs_record","artifact_metadata_record","parent_native_adoption_record"])same(AT[key],null,"authority original field unbound "+key);
same(B.state,"INACTIVE_SOURCE_ONLY","activation remains inactive");
for(const key of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])same(B[key],null,"inactive current control "+key);
same(B.controller_git_blob,I.roles.host,"inactive controller pin");same(B.spec_git_blob,I.roles.spec,"inactive spec pin");same(B.workflow_git_blob,I.roles.workflow,"inactive workflow pin");
const load=block(H,"load_spec"),bound=block(H,"require_parent"),pre=block(H,"source_preflight"),ctor=block(H,"__init__"),run=block(H,"run");
has(load,'SPEC_GIT',"spec exact pin guard");has(H,'SPEC_GIT = "'+I.roles.spec+'"',"literal selected spec Git");
has(load,'"INACTIVE_SOURCE_ONLY_REUSABLE177_AUTHORITY_UNBOUND"',"spec recognizes inactive state");
has(bound,'spec["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"',"functional bound state is explicit");
has(bound,'spec["root_authority_source_pending"] is False',"real authority required before intake");
order(pre,"require_parent(spec)",'h.current_environment(spec)',"parent gate precedes current environment");
order(pre,"require_parent(spec)",'root_directory(os.environ["GITHUB_WORKSPACE"])',"parent gate first before workspace/runtime actions");
ok(!ctor.includes("super(")&&!ctor.includes("h.RemainingFourHost.__init__"),"no legacy constructor with historical requests");
has(ctor,'"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0',"fresh current request counters");
order(run,"require_parent(self.spec)","self.current_job(token)","real parent gate precedes metadata request");
order(run,"self.current_job(token)","self.acquire(token)","actual current job precedes sole compact intake");
order(run,"self.acquire(token)","self.authenticate_reusable177(path)","whole physical compact precedes inner view");
order(run,"self.authenticate_reusable177(path)","self.materialize_runtime()","complete compact precedes runtime extraction");
order(run,"self.materialize_runtime()","self.execute_component()","complete R95 precedes native input");
has(pre,'{w["active_path"]:"A",w["activation_path"]:"M"}',"exact two-path activation");
has(pre,'[source["source_commit"],activation["base_commit"]]','exact single clean base');
has(pre,'wr == ar and active == inactive',"active workflow literal equals reviewed inactive workflow");
has(pre,'state="INACTIVE_SOURCE_ONLY",base_commit=None',"clean base inactive counterpart");
has(pre,'expected_sources == spec["producer"]["source_records"]',"parent47 source map independently derived");
has(pre,'path = cfg["directory"]+"/"+relative',"new texts canonical component path projection");
has(pre,'path = cfg["directory"]+"/"+row["path"]',"helpers canonical component path projection");
has(pre,'observed_free_bytes >= spec["limits"]["minimum_free_bytes_before_intake"]',"observed pre-intake free bytes required");
for(const key of ["host","spec"])has(W,I.roles[key],"workflow exact "+key+" pin");
for(const t of ['timeout --signal=TERM --kill-after=3s 3300s','ulimit -v 8388608','fetch-depth: 2','persist-credentials: false','compression-level: 0','include-hidden-files: true','if-no-files-found: error'])has(W,t,"workflow fixed control "+t);
ok(!W.includes("compact")||!W.includes("post-primary derivative"),"current workflow adds no new reusable output writer");
same(A.output.primary_only,true,"primary-only current output API");same(A.output.optional_artifact,false,"no current companion writer selected");


const authority=block(H,"validate_runtime_authority"),wrappers=block(H,"wrapper_members"),
 authenticate=block(H,"authenticate_reusable177"),originals=block(H,"validate_compact_originals"),
 rt=block(H,"materialize_runtime"),inputs=block(H,"prepare_direct_inputs"),binding=block(H,"prepare_component_binding"),
 execute=block(H,"execute_component"),close=block(H,"close"),exp=block(H,"export_original_component_binding"),
 retire=block(H,"retire_verified_runtime_scratch"),collect=block(H,"collect"),main=block(H,"main");
const transport=pool["cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"].body;
const acquire=block(transport,"acquire"),request=block(transport,"response_parent"),zip=block(transport,"zip_members"),stream=block(transport,"stream_member");
same(S.transport.record,pool["cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"].record,"unchanged complete transport bytes");
same(S.runtime_helper.record,pool["9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"].record,"unchanged complete R95 helper bytes");
same(S.transport.path,S.workflow.packet_directory+"/helpers/custody_transport.py","exact transport path");
same(S.runtime_helper.path,S.workflow.packet_directory+"/helpers/exact_r95.py","exact R95 helper path");
has(request,'self.counts["parent_archive_endpoint_requests"] == 0',"sole artifact endpoint guard");
has(request,'self.job_id is not None',"metadata binds job before artifact request");
has(request,'self.counts["parent_storage_transfers"] = 1',"sole storage transfer accounting");
has(acquire,'total == art["bytes"] and digest.hexdigest() == art["sha256"]',"whole uploaded wrapper byte/SHA authentication");
has(acquire,'partial.chmod(0o444)',"whole current wrapper made readonly");
has(acquire,'self.archive_record = file_record(final, art["bytes"], tick=self.remaining)',"whole current wrapper Git recomputed");
for(const s of ['name not in names','not info.flag_bits & 1','ZIP contains a link or special file','not (set(members) & directories)','total <= total_limit'])has(zip,s,"reused ZIP safety "+s);
for(const s of ['info.file_size == expected["bytes"]','archive.open(info, "r")','count <= info.file_size','sha.update(block)','gh.update(block)','expected_record(rec, projected(expected), info.filename)'])has(stream,s,"full original leaf authentication "+s);
same(S.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"],"only two complete wrapper members");
same(S.compact_intake.allowed_upload_roots,["","p196-foundation177-relaxed-witness-reusable-output/"],"two declared artifact root mappings");
ok(S.compact_intake.wrapper_regular_files===2&&S.compact_intake.full_inner_inventory_required&&S.compact_intake.unlisted_member_allowed===false,"complete wrapper and inner set contract");
ok(S.compact_intake.creation_only_allowed_for_intake===false&&S.compact_intake.failed_or_omitted_creation_allowed_for_intake===false,"no absent/creation-only carrier authorization");
has(wrappers,'set(physical) != names',"wrapper regular-member bijection");
has(wrappers,'len(candidates) == 1',"unique exact logical upload-root mapping");
for(const s of ['marker["created"] is True and marker["usable_compact"] is True','marker["failure"] is None','value["execution"] == {k:p[k]','value["compact_artifact"] == {**p["artifact"],"name":p["artifact_name"]}','value["primary_artifact"] == p["primary_artifact"]'])has(authority,s,"Root parent marker/execution join "+s);
for(const s of ['creation["primary_upload_outcome"] == "success"','creation["created"] is creation["usable_compact"] is True',
 'creation["archive_record"] == p["inner_archive_record"]','creation["compact_binding_record"] == p["compact_binding_record"]',
 'creation["zip_roundtrip_all_member_bytes_verified"] is True','creation["current_primary_artifact"] is creation["compact_artifact"] is None',
 'creation["current_artifact_metadata_binding_pending"] is True','creation["failure"] is None',
 'creation[key] == marker[key]','h.TimedSeekReader(inner_stream,p["inner_archive_record"]["bytes"],self.remaining)',
 'all(info.compress_type == zipfile.ZIP_STORED for info in physical.values())',
 'set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name}',
 'complete_record(record,"Compact member "+name)','payload == binding["selected_payload_bytes"] == creation["selected_payload_bytes"]',
 'for name,record in sorted(files.items())','self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)',
 'self.validate_compact_originals(binding,creation,files)','self.current_parent_authenticated = True'])
 has(authenticate,s,"complete compact source guard "+s);
order(authenticate,'self.stream_member(outer,members[cfg["archive_file"]]',"with outer.open","whole inner ZIP hashed before seekable view");
order(authenticate,"self.validate_compact_originals(binding,creation,files)","self.current_parent_authenticated = True","complete originals before authenticated flag");
order(authenticate,'file_record(path,p["artifact"]["bytes"]',"self.current_parent_authenticated = True","whole wrapper reauthenticated before authorization");
ok(!authenticate.includes('self.out/"inner')&&!authenticate.includes("extractall("),"no materialized inner archive or broad extraction");
for(const s of ['binding["current_primary_artifact"] is binding["compact_artifact"] is None',
 'binding["partial_prefix_is_batch_success"] is False','binding["completed_prefix_requires_separate_root_and_peer_admission"] is True',
 'primary["status"] == "COMPLETE_OUTPUT_INVENTORY"','not primary["custody_errors"]','not primary["unverified_diagnostic_files"]',
 'name in primary_files','expected_record(record,projected(primary_files[name])',
 'source["source_records"] == prod["source_records"]','member = "source/"+relative.replace("/","__")',
 'job["id"] == p["job_id"] and job["run_id"] == p["run_id"]','job["head_sha"] == p["source_commit"]',
 'retired["retired"] is True and retired["expanded_regular_files"] == 4672',
 'creation["observed_free_bytes_before"] >= creation["required_free_bytes"]'])has(originals,s,"literal parent provenance guard "+s);
has(P,'new_bytes(self.out/"source"/relative.replace("/","__")',"parent source writer uses identical flattening");
const pc=block(P,"compact");
for(const key of ["current_parent_artifact","current_parent_root_adoption_record","current_parent_independent_review_record","source_preflight_record",
 "native_controller_record","native_scope_record","native_counts","runtime_archive_record","runtime_manifest_sha256","runtime_regular_file_count",
 "runtime_retirement_record","accepted_object_members","excluded_unaccepted_object_records","accepted403_context","accepted399_context",
 "worker_completed_prefix_modules","selected_files","selected_payload_bytes","current_primary_artifact","compact_artifact",
 "current_artifact_metadata_binding_pending","partial_prefix_is_batch_success","primary_upload_step_success_observed"])
 has(pc,'"'+key+'":',"literal compact producer emits "+key);
for(const key of ["created","usable_compact","zip_roundtrip_all_member_bytes_verified","primary_upload_outcome","archive_record",
 "compact_binding_record","primary_binding_record","runtime_retirement_record","required_free_bytes","projected_zip_envelope_bytes",
 "selected_completed_prefix_modules","excluded_unaccepted_object_records","current_artifact_metadata_binding_pending"])
 has(pc,'"'+key+'":',"literal creation producer defines "+key);
same(S.producer.current_runtime_member,"runtime-cache/exact-r95.zip","exact direct R95 selected member");
same(S.producer.current_context_prefix,"child/context/","exact Foundation selected context prefix");
ok(S.foundation.context["P196/Foundations/LychrelDigitSums.lean"].git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.context["P196/Foundations/LychrelDigitSums.olean"].git_blob==="63f80c5d3211e3835241337b7622593246519fb3","literal accepted Foundation source/object");
has(authenticate,'selected[member] = "parent177/context-original/"+relative',"only Foundation context selected for direct native input");
has(rt,'self.current_parent_authenticated and self.runtime_archive_record is not None',"complete parent custody before exact R95");
has(rt,'manifest_record["sha256"] == self.spec["runtime"]["manifest_sha256"]',"authenticated exact manifest before capacity use");
has(rt,'expanded_bytes = sum(x["bytes"] for x in regular)',"actual manifest expanded bytes");
has(rt,'observed_free = shutil.disk_usage(self.tmp).free',"actual free-space observation");
has(rt,'observed_free >= required_free',"exact phase free-space guard");
has(rt,'adapter = object.__new__(r95.RuntimeBootstrap)',"literal runtime extractor without historical bootstrap constructor");
has(rt,'adapter.counts = {"runtime_archive_endpoint_request_attempts":0}',"runtime local custody adds no provider request");
has(rt,'inventory = adapter.extract_runtime(runtime_path)',"full literal exact R95 extraction validator");
has(rt,'inventory["host_runtime_provider_request_attempts"] == 0',"runtime provider count remains0");
same(S.limits.parent_max_archive_bytes,2149580800,"finite wrapper bytes cap");
same(S.limits.parent_expanded_bytes,2148532224,"finite wrapper expanded cap");
same(S.compact_intake.inner_archive_cap,2147483648,"finite inner ZIP2GiB");
same(S.compact_intake.inner_payload_cap,2113929216,"finite selected compact payload");
same(S.limits.collection_total_bytes,6442450944,"finite output6GiB");
same(S.output_budget.predicted_upper_bound,5665512492,"explicit source planning upper bound");
same(["parent_wrapper_cap","direct_runtime_bytes","target_object_and_ilean_ceiling","current_native_stream_ceiling","other_source_context_receipt_reserve"].reduce((n,k)=>n+S.output_budget[k],0),S.output_budget.predicted_upper_bound,"complete output-reserve arithmetic");
ok(S.output_budget.predicted_upper_bound<S.limits.collection_total_bytes,"planning reserve below output bound");


sameKeys(A.direct_input_files,NA.direct_input_files,"outer/native exact direct3 file names");
sameKeys(NA.direct_input_files,["foundation-context/P196/Foundations/LychrelDigitSums.lean","foundation-context/P196/Foundations/LychrelDigitSums.olean","foundation-copy.original.json"],"only accepted Foundation pair and genuine current copy receipt");
same(A.native_binding_keys,S.component.binding_keys,"outer API exact native binding keys");
same(S.component.binding_keys,NA.binding.keys,"host/native binding23 interface");
sameKeys(S.component.binding_keys,Object.keys(NB),"literal inactive/native binding key set");same(S.component.binding_keys.length,23,"binding23");
same(S.foundation_copy_contract.required_fields,N.foundation_copy_contract.required_fields,"host/native exact copy30 keyset");
same(S.foundation_copy_contract.required_fields.length,30,"copy30");
const copyLiteral=inputs.slice(inputs.indexOf("copy = {"),inputs.indexOf("require(set(copy)"));
sameKeys([...new Set(quotedKeys(copyLiteral).concat(["source_commit","base_commit","run_id","attempt"]))],S.foundation_copy_contract.required_fields,"all actual copy constructor fields equal literal30");
const bindLiteral=binding.slice(binding.indexOf("binding = {"),binding.indexOf("require(set(binding)"));
sameKeys([...new Set(quotedKeys(bindLiteral))],S.component.binding_keys,"all actual binding constructor fields equal literal23");
for(const s of ['self.current_parent_authenticated and self.runtime_materialization_record is not None',
 'for name,expected in self.spec["foundation"]["context"].items()','expected_record(record,projected(expected)',
 '"current_carrier_record":native_pin(self.archive_record)','"current_runtime_archive_record":native_pin(self.runtime_archive_record)',
 '"root_input_review":self.source["root_host_review"]','"current_host_source_review":self.source["root_host_review"]',
 '"historical_archive_extractions":0','"current_native_prior_attempts":0','seen == self.input_manifest and len(seen) == 3','os.rename(staging,self.inputs)'])
 has(inputs,s,"genuine direct Foundation copy guard "+s);
for(const s of ['"whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"])',
 '"current_carrier_record":native_pin(self.archive_record)','"foundation_copy_receipt_record":native_pin(self.foundation_copy_record)',
 '"job_name":self.spec["workflow"]["job_key"]','self.component.check_binding(binding,self.scope)',
 'new_bytes(self.out/"receipts/current-component-binding.json",raw,self.out,readonly=True)'])
 has(binding,s,"native actual binding join "+s);
order(execute,"binding,raw = self.prepare_component_binding()","self.component.Foundation222(","binding/copy originals precede native constructor");
has(execute,"self.component.Foundation222(self.scope,self.scope_raw,binding,raw)","literal native constructor invocation");
has(execute,"gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}","zero preinstalled project objects before literal restoration");
for(const t of ['gate.protected_inputs[str(path)] = actual','self.out/self.spec["paths"]["current_compact_binding"]',
 'self.out/self.spec["paths"]["current_creation"]','self.out/self.spec["paths"]["runtime_zip"]',
 'self.out/"receipts/current-component-binding.json"','self.out/self.spec["paths"]["parent_validation"]'])
 has(execute,t,"protected exact custody source "+t);
order(execute,"gate.run()","gate.close_receipt(failure)","native closes original attempt after success/failure");
order(execute,"gate.close_receipt(failure)",'require(failure is None',"native failure cannot pass full component success gate");
has(execute,'set(gate.raw_exporter.completed) == expected_raw',"complete success raw-set equality");
has(execute,'not gate.raw_exporter.missing_members and not gate.export_errors',"no missing/export-error success");
const raw=[];
for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+name+"/"+t);raw.push(name+".json");}
for(let n=1;n<=6;n++){const name=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+name+"/"+t);raw.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
raw.push("foundation222-foundation-validation.json","foundation222-acceptance.json","attempt-result.json");
same(raw,NA.output.native_raw_members,"complete literal49 native success names");
ok(raw.length===49&&new Set(raw).size===49,"unique49 native members");
same(S.output_raw_contract.native,N.output_contract,"host/native raw contract identical");
same(S.output_raw_contract.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"two separate genuine originals");
ok(S.output_raw_contract.overlap===0&&!S.output_raw_contract.native.separate_host_originals_added_to_native,"49+2 remains disjoint");
same(A.native_originals,49,"outer API49 native");same(A.separate_originals,2,"outer API2 separate");
const ex=S.host_binding_export;
same(ex.schema,"p196-foundation222-host-original-binding-copy-export-v1","exact new exporter schema");
same(ex.prefix,"FOUNDATION222_HOST_BINDING","exact new exporter prefix");
same(ex.first_transfer_id,9900000000,"exact first separate transfer");same(ex.maximum_files,2,"second transfer computed ordinal1");
same(ex.members,S.output_raw_contract.separate_host_originals,"emitted two member names");
same([ex.per_file_bytes,ex.total_original_bytes,ex.console_bytes,ex.chunk_raw_bytes,ex.chunk_base64_bytes,ex.wall_seconds],[1048576,2097152,4194304,12288,16384,20],"bounded original-only framing");
for(const s of ['cfg["schema"] == "p196-foundation222-host-original-binding-copy-export-v1"','cfg["prefix"] == "FOUNDATION222_HOST_BINDING"',
 'cfg["first_transfer_id"] == 9900000000','transfer = cfg["first_transfer_id"] + ordinal','base64.b64encode(part).decode("ascii")',
 'missing.append(member)','errors.append({"member": member','"native_raw_members_added": 0','"missing_originals_synthesized": 0',
 '"run_id": os.environ.get("GITHUB_RUN_ID")','"attempt": os.environ.get("GITHUB_RUN_ATTEMPT")'])
 has(exp,s,"literal bounded exporter "+s);
has(close,'"FAILED_NO_FULL_FOUNDATION222_ACCEPTANCE"',"host failure remains no full admission");
has(close,'"native_failure":self.native_failure',"native failure original retained");
has(close,'"component_started":self.component_started,"component_closed":self.component_closed',"attempt state explicit");
has(close,'"inner_archive_record":self.inner_archive_record',"virtual inner original identity retained");
has(retire,'host.get("component_closed") is not True',"no runtime retirement before native close");
for(const s of ['"SCRATCH_RETAINED_NO_NATIVE_CLOSE_RECEIPT"','"SCRATCH_RETAINED_NATIVE_NOT_CLOSED"',
 'Retained exact R95 before scratch retirement','Original runtime materialization ZIP',
 'Immutable runtime leaf changed before retirement','Pinned runtime link changed before retirement',
 'observed == leaves|extra','sum(row["type"] == "file" for row in expected.values()) == 4672',
 'total == materialization["expanded_regular_bytes"]','shutil.rmtree(runtime)','Retained original R95 after scratch retirement',
 '"whole_current_compact_removed":False','"native_outputs_removed":False','"original_evidence_removed":False'])
 has(retire,s,"bounded runtime retirement "+s);
order(retire,'host.get("component_closed") is not True',"shutil.rmtree(runtime)","native close guard before redundant-runtime deletion");
order(retire,"observed == leaves|extra","shutil.rmtree(runtime)","whole runtime immutable inventory before deletion");
order(collect,"export_original_component_binding(spec,out)","retire_verified_runtime_scratch(spec,out,remaining)","binding/copy originals exported before retirement");
order(collect,"os.rename(path,target)","retire_verified_runtime_scratch(spec,out,remaining)","current input/native outputs moved before retirement");
has(collect,'"PARTIAL_OUTPUT_INVENTORY"',"honest partial custody state");
has(collect,'"UNVERIFIED_DIAGNOSTIC_BYTES"',"unverified present bytes preserved explicitly");
has(collect,'fallback.append(str(path))',"failed relocation retains explicit fallback");
has(collect,'runtime_verified = runtime == spec["runtime_archive_record"]',"collected runtime still exact");
has(collect,'expected_record(projected(copy["current_carrier_record"]),files[spec["paths"]["archive"]]',"copy physical carrier collector projection");
has(collect,'expected_record(projected(copy["current_runtime_archive_record"]),runtime',"copy runtime collector projection");
has(collect,'"native_acceptance_claimed_by_collector":False',"collector never creates proof admission");
has(collect,'"physical_inner_archive_copies":0,"inner_archive_virtual":True',"collector retains virtual custody qualification");
has(collect,'require(not errors and not unverified',"partial collection cannot silently pass");
has(main,'workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(spec,raw)',"main source preflight before host construction");
order(main,"source_preflight(spec,raw)","host = Foundation222Reusable177Host","entry applicability proven before host object");
has(main,'if args == ["collect"]:',"collection preserves failures independently of bound source preflight");
ok(E.authorship_disclosure.selected_host_author==="StripStatesReview"&&E.authorship_disclosure.reviewer==="ZeroGapReview","authorship limits explicit");
return {schema:"p196-foundation222-host-independent-functional-source-checks-v1",
 status:"PASS_SOURCE_ONLY_FULL_FUNCTIONAL_HOST_REVIEW_PARENT_AND_CURRENT_UNBOUND",
 selected:index.selected,author_index:E.author_index.record,complete_author_input:input.source_input.record,
 full_inverse:I.inverse_record,source_counts:{supplied:30,preflight:33,runtime:34},
 native_scope:{modules:2,endpoints:9,arguments:222,stages:6,raw_native:49,separate_host_originals:2,contexts:[[1,2],[1,6],[3,8]],prior:{attempts:0,wall_seconds:0,cpu_seconds:0},group:{wall_seconds:1200,cpu_seconds:1200}},
 parent_observations:null,current_execution:null,current_native_admission:null,
 qualification:"Source text, whole-byte identity, inverse and producer/consumer interface review only. No Python parse/runtime, native, actual-reader, decoder, fixture, original-provider or historical gate was executed. A genuine parent binding requires its own exact reviewed source delta.",
 operations:{independent_source_gate_invocations:1,author_or_closed_gate_invocations:0,python_ast_native_actual_decoder_fixture_invocations:0,original_provider_or_archive_requests:0,ref_mutations:0},
 checks,check_count:checks.length};
}
