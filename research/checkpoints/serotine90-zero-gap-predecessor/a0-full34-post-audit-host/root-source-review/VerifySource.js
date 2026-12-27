function reviewBoundFull34PostAuditSource(input,U){
const checks=[],norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const same=(a,b)=>U.equalLosslessValues(a,b);
function ok(v,n){if(!v)throw Error("Full34 Root source: "+n);checks.push(n);}
function eq(a,b,n){ok(same(a,b),n);}
function id(raw){return U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));}
function auth(w,n){const raw=w&&(w.body??w.raw);ok(w&&typeof raw==="string"&&w.record,n+" complete wrapper");U.assertIdentity(id(raw),norm(w.record),n);checks.push(n+" exact whole bytes");return raw;}
function has(raw,s,n){ok(raw.includes(s),n);}
function block(raw,name,indent=4){
 const lines=raw.split("\n"),needle=" ".repeat(indent)+"def "+name+"(";
 const starts=lines.flatMap((s,i)=>s.startsWith(needle)?[i]:[]);
 ok(starts.length===1,"one function "+name);
 const start=starts[0];let end=lines.length;
 for(let i=start+1;i<lines.length;i++)if(lines[i].trim()&&!lines[i].trim().startsWith("#")&&lines[i].search(/\S/)<=indent){end=i;break;}
 return lines.slice(start,end).join("\n");
}
eq(input.author_input.serialization,"JSON.stringify(value,null,2) + newline","exact author input reversible serialization");
const A=JSON.parse(auth({body:JSON.stringify(input.author_input.value,null,2)+"\n",record:input.author_input.record},"complete author input"));
const published=JSON.parse(auth(input.author_index,"author source index"));
const handoff=JSON.parse(auth(input.custody_authority,"genuine Root362 custody authority"));
const hostActual=JSON.parse(auth(input.root_host_actual_result,"Root362 host actual result"));
eq(id(auth(A.utility,"unchanged byte utility")).computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","literal byte utility");
const files={},records={};
for(const [path,w]of Object.entries(A.runtime_files)){files[path]=auth(w,"runtime "+path);records[path]=id(files[path]);}
const V=JSON.parse(auth(A.inverse,"complete source inverse"));
const pool={};for(const [git,raw]of Object.entries(V.source_pool)){ok(typeof raw==="string","whole inverse source body "+git);eq(id(raw).computed_git_blob,git,"inverse pool identity "+git);pool[git]=raw;}
let stageCount=0,positionCount=0,literal=0,changed=0,created=0;const paths=[];
for(const p of V.pairs){
 ok(typeof pool[p.before_ref]==="string"&&typeof pool[p.after_ref]==="string","pair source recovery "+p.after_path);
 let raw=pool[p.before_ref];U.assertIdentity(id(raw),norm(p.before_record),"whole pair before "+p.after_path);
 for(const s of p.stages){
  U.assertIdentity(id(raw),norm(s.before_identity),"stage before "+s.label);
  const positions=[...s.positions].sort((a,b)=>a.offset-b.offset);
  let end=0;for(const q of positions){ok(Number.isSafeInteger(q.offset)&&q.offset>=end&&typeof q.before==="string"&&typeof q.after==="string","nonoverlapping exact span "+s.label);end=q.offset+q.before.length;}
  let after=raw;for(const q of [...positions].reverse()){eq(after.slice(q.offset,q.offset+q.before.length),q.before,"exact old span "+s.label);after=after.slice(0,q.offset)+q.after+after.slice(q.offset+q.before.length);}
  U.assertIdentity(id(after),norm(s.after_identity),"stage after "+s.label);
  let shift=0;const undo=positions.map(q=>{const z={...q,newOffset:q.offset+shift};shift+=q.after.length-q.before.length;return z;});
  let back=after;for(const q of undo.reverse()){eq(back.slice(q.newOffset,q.newOffset+q.after.length),q.after,"exact new span "+s.label);back=back.slice(0,q.newOffset)+q.before+back.slice(q.newOffset+q.after.length);}
  eq(back,raw,"complete reverse stage "+s.label);raw=after;stageCount++;positionCount+=positions.length;
 }
 eq(raw,pool[p.after_ref],"complete forward pair "+p.after_path);U.assertIdentity(id(raw),norm(p.after_record),"whole pair after "+p.after_path);
 ok(Object.hasOwn(files,p.after_path),"inverse selected runtime path "+p.after_path);eq(raw,files[p.after_path],"inverse/current whole source "+p.after_path);
 paths.push(p.after_path);if(p.before_path===null){eq(pool[p.before_ref],"","created source empty predecessor");created++;}else if(p.before_ref===p.after_ref)literal++;else changed++;
}
eq([...paths].sort(),Object.keys(files).sort(),"complete selected runtime inverse coverage");
eq(V.counts,{pairs:paths.length,changed,created,literal,stages:stageCount,positions:positionCount},"complete inverse counters");
eq(V.counts,{pairs:27,changed:5,created:1,literal:21,stages:67,positions:98},"exact final inverse shape");
const D=A.directory+"/",H=files[D+"a0_full34_host.py"],S=JSON.parse(files[D+"host-spec.json"]),Y=files[D+"workflow.inactive.yml"],C=files[D+"compact_companion.py"],B=JSON.parse(files[D+"run-activation.json"]);
ok(typeof H==="string"&&typeof Y==="string"&&typeof C==="string","whole selected host/workflow/selector");
for(const [path,w]of Object.entries(A.literal_native_before)){const before=auth(w,"literal native predecessor "+path);eq(before,files[path],"unchanged complete native file "+path);}
const ND=S.component.directory+"/",Q=JSON.parse(files[ND+"scope.json"]);
eq(published.directory,A.directory,"selected final publication directory");
eq(published.runtime_file_count,Object.keys(files).length,"complete published runtime count");
eq(published.inverse_counts,V.counts,"published whole inverse counters");
for(const [name,path]of [["controller","a0_full34_host.py"],["spec","host-spec.json"],["selector","compact_companion.py"],["workflow","workflow.inactive.yml"],["binding","run-activation.json"]])U.assertIdentity(records[D+path],norm(published.selected[name]),"published exact selection "+name);
for(const [k,v]of Object.entries(published.current_execution))eq(v,null,"published current execution NULL "+k);
eq(auth(A.root362_handoff,"author-contained genuine Root handoff"),input.custody_authority.body,"exact authority original reused");
eq(auth(A.root362_custody,"author-contained genuine Root custody"),input.root_host_actual_result.body,"exact completed362 custody original reused");
eq(records[ND+"a0_full34.py"].computed_git_blob,"ca84f90bdde5de381222acac8453315bcfb59194","unchanged full34 native controller");
eq(records[ND+"scope.json"].computed_git_blob,"59c84b3332703973dd03c252a837763a04d724b5","unchanged full34 native scope");
eq(records[ND+"run-binding.inactive.json"].computed_git_blob,"b6f83064ce2be3a83d30e62a45926e4b3bd17ad2","unchanged full34 native inactive");
eq(S.component.parent_helper.computed_git_blob,"23dae717b3a191fb3300581373dd86eb1bbe8087","literal helper requires regular349 file");
eq(S.component.independent_checks,648,"existing native independent648 reused");
eq(S.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"distinct fixed group1200");
eq(S.component.native_prior_debits,Q.native_prior_debits,"complete new fixed full34 native debit rationale unchanged");
eq([S.component.native_prior_debits.wall_seconds,S.component.native_prior_debits.cpu_seconds],[0,0],"new fixed full34 cohort prior0");
has(S.component.native_prior_debits.reason,"no previous native attempt","distinct source cohort preserves historical costs");
eq(S.native_limits,Q.limits,"all native limits unchanged");
eq(S.preparation_limits,Q.preparation_limits,"all preparation limits unchanged");
eq([S.counts.parent_objects,S.counts.parent_context_files,S.counts.initial_context_files,S.counts.final_objects,S.counts.final_context_files],[27,66,70,29,72],"exact27/66 to29/72 context");
eq([S.counts.new_source_compiles,S.counts.new_object_replays,S.counts.new_full_audits,S.counts.new_full_endpoints,S.counts.explicit_arguments,S.counts.native_stages],[2,2,2,2,34,6],"fixed two full17 consumers only");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","remaining3_objects_installed","retained352_objects_installed","audit_objects_installed","infrastructure_compiles","canonical_ledger_entries_added","historical_archive_requests"])eq(S.counts[k],0,"zero "+k);
for(const r of S.source_files){ok(Object.hasOwn(files,r.path),"complete source member "+r.path);U.assertIdentity(records[r.path],norm(r),"source-spec exact identity "+r.path);}
eq(S.source_files.length,21,"twenty-one unchanged/native helper source rows");
eq(B.state,"INACTIVE_SOURCE_ONLY","current native activation remains inactive");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])eq(B[k],null,"current activation NULL "+k);
for(const [k,v]of Object.entries(S.future))eq(v,null,"current full34 authority NULL "+k);
eq(B.controller_git_blob,records[D+"a0_full34_host.py"].computed_git_blob,"inactive binds selected host");
eq(B.spec_git_blob,records[D+"host-spec.json"].computed_git_blob,"inactive binds selected spec");
eq(B.selector_git_blob,records[D+"compact_companion.py"].computed_git_blob,"inactive binds selected selector");
eq(B.workflow_git_blob,records[D+"workflow.inactive.yml"].computed_git_blob,"inactive binds selected workflow");
has(H,'SPEC_GIT = "'+records[D+"host-spec.json"].computed_git_blob+'"',"literal spec constant updated");
has(C,records[D+"a0_full34_host.py"].computed_git_blob,"selector binds selected host");
for(const file of ["a0_full34_host.py","host-spec.json","compact_companion.py"])has(Y,records[D+file].computed_git_blob,"workflow whole source hash "+file);
eq(handoff.status,"GENUINE_COMPLETE_HOST_CUSTODY_NO_PARENT_NATIVE_CREDIT_REQUIRED","known original362 custody authority");
eq(hostActual.status,"PASS_GENUINE_CURRENT_OLDEST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","genuine completed current362 host output");
eq(id(input.root_host_actual_result.body).computed_git_blob,"cd82882fe84ecf36401b145d5f67c4a74f135808","known Root362 host result identity");
for(const [k,v]of Object.entries(handoff.parent)){if(k!=="terminal_outcome")eq(S.parent[k],v,"genuine362 parent field "+k);}
eq(S.skeleton.actual_parent_authority_bound,true,"observed parent bound before prospective activation");
eq(S.parent.artifact.id,17971991313,"only new current audit primary is eligible");
eq(S.parent.artifact.bytes,6125726744,"actual current compressed size retained");
eq(S.parent.primary_payload_files+1,S.parent.regular_files,"complete413 member count");
eq([S.parent.primary_payload_files,S.parent.regular_files],[412,413],"actual current412+binding");
U.assertIdentity(records[S.parent.root_custody_review_file],norm(S.parent.root_custody_review_record),"whole current root custody file");
eq(files[S.parent.root_custody_review_file],input.root_host_actual_result.body,"exact current Root custody source");
eq(S.parent.primary_binding_record,hostActual.original_markers.custody.value.binding_record,"actual full current binding pointer");
eq([S.parent.output_prefix,S.parent.nested_current356_member,S.parent.runtime_cache_member],["p196-original18-oldest-audit-retained356-evidence/","original/current356-primary.zip","retained/exact-r95.zip"],"literal audit producer route");
eq([S.retained356.nested_current352_member,S.retained352.nested_next18_member],["original/current352-primary.zip","original/current-next18-primary.zip"],"literal virtual356/352 route");
for(const forbidden of [17969286790,17966102054,17964920078,17951617177])ok(S.forbidden_artifact_ids.includes(forbidden),"no old acquisition "+forbidden);
eq(S.producer_reference.host.computed_git_blob,"0308853b93a74551021aabdc33bf173dd85cb0d0","literal audit host producer");
eq(S.producer_reference.spec.computed_git_blob,"a9e8247264858468b771513e954f2660f15f9950","literal audit producer spec");
eq([S.limits.parent_max_archive_bytes,S.limits.parent_expanded_bytes,S.limits.nested356_expanded_bytes,S.limits.nested352_expanded_bytes,S.limits.nested349_expanded_bytes,S.limits.collection_total_bytes],[12884901888,12884901888,10737418240,5368709120,5368709120,17179869184],"explicit finite outer and nested custody bounds");
ok(!S.limits.source_only_bound_qualification.includes("matching the remaining3"),"stale cap qualification removed");
const authAudit=block(H,"authenticate_audit_primary"),auth356=block(H,"authenticate_retained356"),auth352=block(H,"authenticate_retained352_and349"),mat=block(H,"materialize_parent27"),run=block(H,"run"),execute=block(H,"execute_component"),retire=block(H,"retire_derived_next18"),collect=block(H,"collect",0),pre=block(H,"source_preflight",0);
const flag=authAudit.indexOf("self.audit_authenticated = True");
ok(flag>0&&!authAudit.slice(0,flag).includes("self.audit_authenticated"),"corrected audit flag not required before its final assignment");
has(authAudit,'require(self.remaining3_authenticated and self.nested_record is not None',"inner route requires completed historical authentication");
has(mat,"require(self.audit_authenticated and self.remaining3_authenticated","native materialization requires complete current and historical authority");
ok(authAudit.indexOf('self.observed_audit =')<flag&&flag<authAudit.indexOf('new_json(self.out/"receipts/post-audit-primary-authentication.json"'),"current flag set only after full original outcome checks");
has(authAudit,'self.stream_member(archive,members[prefix+name],files[name],destination)',"all current payloads authenticate");
has(auth356,'self.stream_member(archive,members[prefix+name],files[name],destination)',"all retained356 payloads authenticate");
has(auth352,'self.stream_member(archive352, members[old["output_prefix"]+name], files[name], destination)',"all retained352 payloads authenticate");
has(auth352,'self.stream_member(archive349, members349[route349["output_prefix"]+name], files349[name])',"all derived349 payloads authenticate");
has(authAudit,'with archive.open(members[prefix+nested_name],"r") as member_stream:',"356 stays seekable member view");
has(auth352,'with outer.open(outer_members[member], "r") as stream352:',"352 stays seekable member view");
has(auth352,'if name == original349_name else None)',"only required349 archive materialized");
has(auth352,'expected_record(target_record, self.nested_record, "one complete derived349 file")',"derived349 complete identity checked");
has(authAudit,"len(expected_inputs) == 156","all original audit direct156 inputs preserved");
has(authAudit,"len(required) == len(set(required)) == 21","audit success needs19+2 originals");
has(authAudit,"old_outcome[\"oldest_full18_audit_admitted\"] is False","historical356 no retrospective audit success");
has(mat,"len(records) == inp[\"files\"] == 38","exact38 admitted349 inputs");
eq(run.split("self.current_job(token)").length-1,1,"one job metadata call");
eq(run.split("self.acquire(token)").length-1,1,"one current parent acquisition call");
ok(run.indexOf("require_future_parent_ready")<run.indexOf("self.current_job(token)")&&run.indexOf("self.authenticate_audit_primary(path)")<run.indexOf("self.execute_component()"),"source/authority before acquisition and complete authentication before native");
eq(execute.split("gate.run()").length-1,1,"one native component run");
has(execute,"gate.close_receipt(failure)","component closure preserves original failure");
has(execute,"gate.protected_inputs[str(path)] = protected","runtime source closure protected during native execution");
has(retire,"(self.gate is None or self.component_closed)","temporary349 survives component closure");
ok(retire.indexOf('expected_record(outer,self.archive_record')<retire.indexOf("target.unlink()")&&retire.indexOf('expected_record(rec,self.nested_record')<retire.indexOf("target.unlink()"),"both whole current and derived349 reauthenticated before retirement");
has(retire,'result["retained_in_primary_output"] = target.exists() or target.is_symlink()',"failed retirement retains diagnostics");
has(collect,'"whole_audit_verified":verified',"collector independently rehashes whole current parent");
has(collect,'"native_acceptance_claimed_by_collector":False',"collection grants no native credit");
has(collect,'"exact_runtime_zip_retained":files.get("input/runtime-cache/exact-r95.zip")',"exact R95 carried for later work");
has(pre,'== [source["source_commit"], activation["base_commit"]]','exact sole clean parent');
has(pre,'changed == {w["active_path"]: "A", w["activation_path"]: "M"}',"two activation paths only");
has(pre,'["status", "--porcelain=v1", "--untracked-files=all"]',"source checkout must be clean");
has(Y,"cancel-in-progress: false","no cancellation of current proof job");
has(Y,"fetch-depth: 2","activation parent present");
has(Y,"persist-credentials: false","checkout credentials not retained");
has(Y,"ulimit -v 8388608","native8GiB cap");
has(Y,"compression-level: 0","complete exact primary upload");
has(Y,"include-hidden-files: true","hidden originals retained");
ok(Y.indexOf("Upload complete primary custody")<Y.indexOf("Select bounded companion"),"primary completes before optional companion selection");
has(C,'os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success"',"optional companion requires original successful primary upload");
has(C,"matched == set(physical)","complete exact upload expansion equality");
has(C,'spec["paths"]["archive"] not in selected_names',"no recursive whole primary in optional companion");
has(C,'spec["paths"]["derived_next18_archive"] not in selected_names',"no duplicate temporary349 in companion");
has(C,'"OMITTED_NO_PARTIAL_COMPANION_SELECTION"',"optional overflow/failure never truncates originals");
eq(S.companion.maximum_upload_roots,9,"nine exact upload roots");
eq(S.companion.max_selected_bytes,1610612736,"optional1.5GiB cap");
eq(S.companion.max_files,2048,"optional2048 files cap");
return{schema:"p196-root179-bound-full34-post-audit-source-review-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_FULL34_UNEXECUTED",checks,check_count:checks.length,selected:{host:records[D+"a0_full34_host.py"],spec:records[D+"host-spec.json"],selector:records[D+"compact_companion.py"],workflow:records[D+"workflow.inactive.yml"],inactive:records[D+"run-activation.json"]},inverse_counts:V.counts,known_parent:S.parent,current_execution:null,current_native_result:null,root_source_corrections_verified:["premature audit flag removed while final guards retained","explicit outer/nested cap qualification corrected"],operations:{python_or_ast_execution:0,native_execution:0,provider_or_archive_requests:0,original_log_requests:0,actual_verifier_runs:0,old_native_source_gate_reproductions:0},p196:"UNRESOLVED"};
}