function reviewFoundation93PostFull34Source(I,U){
const checks=[],norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
function ok(v,m){if(!v)throw Error("Root full93 source: "+m);checks.push(m);}
function eq(a,b,m){ok(U.equalLosslessValues(a,b),m);}
function auth(w,m){ok(w&&typeof w.body==="string"&&w.record,m+" whole body");U.assertIdentity(id(w.body),norm(w.record),m);checks.push(m+" exact identity");return w.body;}
function has(s,x,m){ok(s.includes(x),m);}
function block(raw,name,indent=4){const lines=raw.split("\n"),prefix=" ".repeat(indent)+"def "+name+"(";const ids=lines.flatMap((s,i)=>s.startsWith(prefix)?[i]:[]);eq(ids.length,1,"unique method "+name);let end=ids[0]+1;while(end<lines.length&&(!lines[end].trim()||lines[end].trim().startsWith("#")||lines[end].search(/\S/)>indent))end++;return lines.slice(ids[0],end).join("\n");}
const A=JSON.parse(auth(I.author_input,"whole author input")),ix=JSON.parse(auth(I.author_index,"selected author index"));
const f34ix=JSON.parse(auth(I.full34_producer_index,"known final full34 producer"));
const root34=JSON.parse(auth(I.full34_root_review,"completed full34 source852"));
eq(id(I.full34_producer_index.body).computed_git_blob,"7fbac788f7f13ca02f75227e0078a17d9fd93cad","exact final full34 source index");
eq(id(I.full34_root_review.body).computed_git_blob,"04f1727445e2128b1f91990fb009fcae6b25f2d4","exact independently reviewed full34 producer");
eq(root34.independent_source_gate.check_count,852,"existing full34 review reused without repetition");
const pool={};for(const [git,w]of Object.entries(A.pool)){eq(w.encoding,"utf-8","pool encoding "+git);pool[git]=auth(w,"pool "+git);eq(id(pool[git]).computed_git_blob,git,"pool key "+git);}
eq(id(auth(A.byte_utility,"literal byte utility")).computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","unchanged byte utility");
const files={},recs={};for(const row of A.selected){ok(typeof row.path==="string"&&!Object.hasOwn(files,row.path),"unique selected source "+row.path);ok(Object.hasOwn(pool,row.body_ref),"whole selected source body "+row.path);U.assertIdentity(id(pool[row.body_ref]),norm(row.record),row.path);files[row.path]=pool[row.body_ref];recs[row.path]=id(files[row.path]);}
eq(Object.keys(files).length,15,"complete15 runtime sources");
eq(ix.runtime_file_count,15,"published runtime count");
let stages=0,positions=0,literal=0;const covered=[];
for(const p of A.inverse.pairs){
 let raw=pool[p.before_ref];ok(typeof raw==="string"&&typeof pool[p.after_ref]==="string","complete inverse pair "+p.path);U.assertIdentity(id(raw),norm(p.before_record),"inverse before "+p.path);
 const snapshots=[];
 for(const s of p.stages){ok(Number.isSafeInteger(s.position)&&s.position>=0&&typeof s.before==="string"&&typeof s.after==="string","exact inverse stage "+s.label);eq(raw.slice(s.position,s.position+s.before.length),s.before,"old span "+s.label);snapshots.push(raw);raw=raw.slice(0,s.position)+s.after+raw.slice(s.position+s.before.length);stages++;positions++;}
 eq(raw,pool[p.after_ref],"full forward inverse "+p.path);U.assertIdentity(id(raw),norm(p.after_record),"inverse after "+p.path);eq(raw,files[p.path],"exact selected inverse "+p.path);
 for(let j=p.stages.length-1;j>=0;j--){const s=p.stages[j];eq(raw.slice(s.position,s.position+s.after.length),s.after,"new span "+s.label);raw=raw.slice(0,s.position)+s.before+raw.slice(s.position+s.after.length);eq(raw,snapshots[j],"full reverse stage "+s.label);}
 eq(raw,pool[p.before_ref],"complete original reconstruction "+p.path);covered.push(p.path);if(!p.stages.length){literal++;eq(p.before_ref,p.after_ref,"literal unchanged component "+p.path);}
}
eq(covered.slice().sort(),Object.keys(files).sort(),"complete selected inverse coverage");
eq(A.inverse.counts,{pairs:15,stages:38,positions:38,literal_copies:11},"closed final inverse count");
eq([stages,positions,literal],[38,38,11],"measured complete inverse count");
const D=A.directory+"/",H=files[D+"foundation_full93_host.py"],S=JSON.parse(files[D+"host-spec.json"]),Y=files[D+"workflow.inactive.yml"],B=JSON.parse(files[D+"run-activation.json"]);
const ND=S.component.directory+"/",Q=JSON.parse(files[ND+"scope.json"]);
for(const [k,p]of [["controller","foundation_full93_host.py"],["spec","host-spec.json"],["workflow","workflow.inactive.yml"],["inactive_activation","run-activation.json"]])U.assertIdentity(recs[D+p],norm(ix.selected[k]),"published selected "+k);
eq(recs[ND+"foundation_full93.py"].computed_git_blob,"a02502cb75274abeedab9f8bde82592fed8675a0","unchanged full93 native controller");
eq(recs[ND+"scope.json"].computed_git_blob,"7e1852c933a6c9db6e76d712cbcadd9e88443432","unchanged full93 native scope");
eq(recs[ND+"run-binding.inactive.json"].computed_git_blob,"b7835502248a22725001c504a094659da27df04d","unchanged full93 native inactive");
eq(S.component.independent_component_index,"52882899870ebd8f2599a54c74cc94f81820a58d","existing native independent510 reused");
eq(S.native_limits,Q.limits,"all native limits literal");
eq(S.native_group_caps,Q.native_group_caps,"all group limits literal");
eq(S.native_prior_debits,Q.prior_native_costs,"all prior costs literal");
eq(S.compact_preparation_limits,Q.preparation_limits,"all local compact preparation limits literal");
eq(S.runtime,Q.runtime,"all R95 source and manifest identities literal");
eq(S.component.native_counts,Q.counts,"entire native scope literal");
eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"distinct fixed1200 cohort");
eq(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0},"new fixed cohort prior0");
eq([S.counts.fresh_modules,S.counts.full_endpoints,S.counts.explicit_arguments,S.counts.native_stages],[2,3,93,6],"full24 then full25+44 only");
eq([S.counts.retained_parent_objects,S.counts.retained_parent_context_files,S.counts.initial_context_files,S.counts.final_context_objects,S.counts.final_context_files],[25,60,64,27,66],"exact retained compact25 context chain");
for(const k of ["accepted_native_reruns","new_parent_objects_installed","whole356_archive_copies","older352_349_extractions","whole_audit_archive_copies","historical_archive_endpoint_requests"])eq(S.counts[k],0,"zero "+k);
eq(S.counts.whole_current_archives_retained,1,"only one whole current full34 archive");
eq(S.counts.local_compact_zip_extractions,1,"one exact compact320 extraction");
eq(S.state,"INACTIVE_FUTURE_FULL34_PRIMARY_UNBOUND","future parent unbound");
eq(B.state,"INACTIVE_SOURCE_ONLY","current activation unbound");
for(const k of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])eq(B[k],null,"activation NULL "+k);
for(const [k,v]of Object.entries(S.future))eq(v,null,"future current execution NULL "+k);
for(const k of ["source_commit","base_commit","run_id","job_id","attempt","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","native_admission_record","outcome","native_attempt_record","native_acceptance_record"])eq(S.parent[k],null,"future parent authority NULL "+k);
for(const [k,v]of Object.entries(S.parent.artifact))eq(v,null,"future parent artifact NULL "+k);
eq(B.controller_git_blob,recs[D+"foundation_full93_host.py"].computed_git_blob,"inactive selected controller");
eq(B.spec_git_blob,recs[D+"host-spec.json"].computed_git_blob,"inactive selected spec");
eq(B.workflow_git_blob,recs[D+"workflow.inactive.yml"].computed_git_blob,"inactive selected workflow");
has(H,'SPEC_GIT = "'+recs[D+"host-spec.json"].computed_git_blob+'"',"exact selected spec constant");
for(const p of ["foundation_full93_host.py","host-spec.json"])has(Y,recs[D+p].computed_git_blob,"workflow literal hash "+p);
eq(S.source_files.length,11,"exact eleven component/helper sources");
for(const r of S.source_files){ok(Object.hasOwn(files,r.path),"whole source member "+r.path);U.assertIdentity(recs[r.path],norm(r),"spec source "+r.path);}
for(const [k,p]of [["host","controller"],["spec","spec"],["workflow","workflow"],["selector","selector"]])U.assertIdentity(norm(S.producer[k]),norm(f34ix.selected[p]),"literal final full34 producer "+k);
const final34Spec=JSON.parse(pool["d5ba308d58939c82181c8f953b77e2a52179533f"]);
const fmap=Object.fromEntries(f34ix.complete_runtime_files.map(r=>[r.path,norm(r.record)]));
const required34=[...final34Spec.source_files.map(r=>r.path),final34Spec.workflow.controller_path,final34Spec.workflow.spec_path,final34Spec.workflow.inactive_path,final34Spec.workflow.companion_path,final34Spec.parent.root_custody_review_file];
eq(required34.length,26,"complete final full34 source26 closure");
eq(S.producer.source_records,Object.fromEntries(required34.map(p=>[p,fmap[p]])),"all26 producer source records exactly selected");
eq(S.producer.native_scope,final34Spec.component.unchanged_scope,"exact prior full34 native-scope metadata");
eq(S.producer.native_group_caps,final34Spec.component.native_group_caps,"prior full34 budget preserved");
eq(S.producer.native_prior_debits,final34Spec.component.native_prior_debits,"prior full34 debit history preserved");
eq(S.producer.materialized_binding_fields,["input_root","runtime_root","whole_current_carrier_custody"],"only three producer materialization replacements");
eq(S.parent.output_prefix,"p196-a0-full34-post-audit-evidence/","new current full34 root");
eq(S.producer.whole_audit_member,"original/current-audit-primary.zip","exact retained audit member");
eq(S.retained_audit.artifact,final34Spec.parent.artifact,"known past362 identity");
eq(S.retained_audit.binding_record,final34Spec.parent.primary_binding_record,"known past362 binding");
eq([S.retained_audit.regular_files,S.retained_audit.payload_files],[413,412],"known past362 complete inventory");
eq(Object.keys(S.audit_producer.source_records).length,14,"all14 old audit sources retained");
eq(S.nested356.artifact,final34Spec.retained356.artifact,"exact historical356 carrier");
eq(S.nested356.compact_member,"retained/compact320.zip","existing compact320 direct member");
eq([S.paths.archive,S.paths.compact_zip],["original/current-full34-primary.zip","retained/compact320.zip"],"one current archive and compact selected");
eq([S.limits.parent_max_archive_bytes,S.limits.parent_expanded_bytes,S.limits.audit_expanded_bytes,S.limits.nested_expanded_bytes,S.limits.collection_total_bytes],[18253611008,18253611008,12884901888,10737418240,23622320128],"explicit17GiB/12GiB/10GiB/22GiB finite custody caps");
eq([S.output_raw_contract.native_success_files,S.output_raw_contract.separate_host_binding_files],[49,2],"native49 plus two separate binding originals");
eq(S.output_raw_contract.optional_companion,false,"whole primary only");
eq(S.host_binding_export.prefix,"FOUNDATION93_HOST_BINDING","distinct binding framing");
eq(S.host_binding_export.first_transfer_id,8900000000,"distinct binding transfer IDs");
const pre=block(H,"source_preflight",0),bound=block(H,"require_bound",0),outer=block(H,"authenticate_parent"),audit=block(H,"authenticate_retained_audit"),nested=block(H,"read_nested_compact"),run=block(H,"run"),execute=block(H,"execute_component"),collect=block(H,"collect",0);
has(pre,'== [source["source_commit"],activation["base_commit"]]','one sole clean parent');
has(pre,'changed == {w["active_path"]:"A",w["activation_path"]:"M"}',"exact two-path activation");
has(pre,'["status","--porcelain=v1","--untracked-files=all"]',"clean checkout");
has(pre,'require(len(records) == 16',"eleven runtime plus host/spec/workflow and two genuine authority records");
has(bound,'require(p["native_admission_record"] is None',"no proof credit imported from full34");
has(bound,'if outcome["terminal_conclusion"] == "success":',"genuine parent success and failure branches");
has(outer,'self.stream_member(archive,members[prefix+name],files[name],destination)',"all current full34 payloads hashed");
has(outer,'len(members) == p["regular_files"] == p["payload_files"]+1',"complete outer directory");
has(outer,'set(members) == {prefix+name for name in files}|{bname}',"exact outer binding-member bijection");
has(outer,'set(template) == set(current_binding) == set(materialized_binding)',"both required original component bindings");
has(outer,'self.authenticate_retained_audit(retained,files[whole])',"virtual retained audit authority");
ok(outer.indexOf("self.parent_authenticated=True")>outer.indexOf("self.authenticate_retained_audit(retained,files[whole])"),"parent flag set only after full nested authentication");
has(audit,'self.stream_member(archive,members[prefix+name],files[name],destination)',"all retained audit payloads hashed");
has(audit,'current_raw == materialized_raw and current_binding == materialized_binding',"old audit identical raw binding originals");
has(audit,'self.read_nested_compact(archive,members[prefix+whole],files[whole])',"historical356 compact route");
ok(audit.indexOf("self.audit_authenticated=True")>audit.indexOf("self.read_nested_compact("),"audit flag follows exact compact authority");
has(nested,'with outer.open(whole_info,"r") as stream:',"virtual356 without whole copy");
has(nested,'self.out/self.spec["paths"]["compact_zip"]',"only compact leaf materialized");
has(nested,'value["retained_objects"] == 25 and value["retained_context_files"] == 60',"exact25/60 known restoration");
has(nested,'value["native_parent"] == self.scope["admitted_parent"]',"same admitted mathematical parent");
eq(run.split("self.current_job(token)").length-1,1,"one current metadata call");
eq(run.split("self.acquire(token)").length-1,1,"one current archive intake");
ok(run.indexOf("self.authenticate_parent(path)")<run.indexOf("self.execute_component()"),"complete custody before native");
eq(execute.split("gate.run()").length-1,1,"one exact native component execution");
has(execute,"prepared.authenticate().materialize_runtime()","literal CompactInput and runtime materialization");
has(execute,"self.gate.close_receipt(failure)","always preserve native closure");
has(execute,'gate.protected_inputs[str(outer)]=protected',"whole current archive protected through native");
has(collect,'"native_acceptance_claimed_by_collector":False',"collector grants no proof credit");
has(collect,'"optional_companion_selected":False',"no current optional-companion ambiguity");
has(collect,'"whole_current_full34_verified":verified',"complete current archive byte recheck");
has(collect,'"retained_compact320_verified":compact_verified',"exact compact byte recheck");
has(Y,"cancel-in-progress: false","no cancellation");
has(Y,"fetch-depth: 2","exact clean parent available");
has(Y,"persist-credentials: false","no retained checkout credential");
has(Y,"ulimit -v 8388608","explicit8GiB limit");
has(Y,"compression-level: 0","complete raw primary upload");
has(Y,"include-hidden-files: true","hidden original receipts retained");
return{schema:"p196-root179-full93-post-full34-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_PARENT_AND_CURRENT_EXECUTION_UNBOUND",checks,check_count:checks.length,selected:ix.selected,complete_inverse_counts:A.inverse.counts,native_component_unchanged:true,scope:ix.scope,source_review_only:true,actual_native_result:null,operations:{source_gate_invocations:1,old_author_gate_reproductions:0,native_processes:0,provider_or_archive_requests:0,actual_verifier_invocations:0,synthetic_fixtures:0},p196:"UNRESOLVED"};
}