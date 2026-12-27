function verifyOldestAuditHostIndependent(I,U){
const checks=[],R=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
function ok(v,n){checks.push({name:n,status:v?"PASS":"FAIL"});if(!v)throw Error(n);}
function eq(a,b,n){ok(stable(a)===stable(b),n);}
function auth(p,n){ok(p&&typeof p.raw==="string"&&p.record,n+" whole bytes");eq(R(U.rawIdentity(U.utf8Encode(p.raw))),R(p.record),n+" exact identity");return p.raw;}
function has(s,t,n){ok(s.includes(t),n);}
const inverse=JSON.parse(auth(I.inverse,"inverse")),prepared=JSON.parse(auth(I.prepared,"runtime index")),sources={},records={};
eq(inverse.counts,{complete_pairs:15,whole_mutations:4,literal_copies:11},"15 exact inverse pairs");
let copies=0,mutations=0;
for(const p of inverse.pairs){const before=auth(p.before,p.path+" before"),after=auth(p.after,p.path+" after");ok(!Object.hasOwn(sources,p.path),"unique path "+p.path);let raw=before;
for(const s of p.stages){eq(R(U.rawIdentity(U.utf8Encode(raw))),R(s.before),"stage before "+s.label);eq(s.offset_units,"UTF16_CODE_UNITS","offset unit "+s.label);let next=raw;
for(const o of [...s.positions].sort((a,b)=>b-a)){eq(next.slice(o,o+s.old.length),s.old,"exact old span "+s.label);next=next.slice(0,o)+s.new+next.slice(o+s.old.length);}
eq(R(U.rawIdentity(U.utf8Encode(next))),R(s.after),"stage after "+s.label);let back=next;const offsets=[...s.positions].sort((a,b)=>a-b).map((o,j)=>o+j*(s.new.length-s.old.length));
for(const o of offsets.reverse()){eq(back.slice(o,o+s.new.length),s.new,"exact new span "+s.label);back=back.slice(0,o)+s.old+back.slice(o+s.new.length);}
eq(back,raw,"full inverse "+s.label);raw=next;}
eq(raw,after,"whole pair result "+p.path);if(p.kind==="literal-source-copy"){eq(before,after,"literal reuse "+p.path);copies++;}else mutations++;sources[p.path]=after;records[p.path]=R(p.after.record);}
eq([copies,mutations],[11,4],"eleven reused files; four outer derivations");
eq(Object.keys(sources).sort(),prepared.runtime_files.map(x=>x.path).sort(),"all fifteen runtime paths");
for(const row of prepared.runtime_files)eq(records[row.path],R(row),"selected pin "+row.path);
const P=prepared.paths,H=sources[P.controller],S=JSON.parse(sources[P.spec]),Y=sources[P.workflow_inactive],A=JSON.parse(sources[P.activation]),D=S.component.directory+"/",N=sources[D+S.component.module_file],Q=JSON.parse(sources[D+"scope.json"]),B=JSON.parse(sources[D+"run-binding.inactive.json"]);
eq(records[P.controller].computed_git_blob,"0308853b93a74551021aabdc33bf173dd85cb0d0","outer controller fixed");
eq(records[P.spec].computed_git_blob,"a9e8247264858468b771513e954f2660f15f9950","outer spec fixed");
eq(records[P.workflow_inactive].computed_git_blob,"ab957a79f2c8fa41c0e1120b3038a88ebb4c1386","workflow fixed");
const NI=JSON.parse(auth(I.native_author_index,"native author index"));
for(const [key,path,ik]of[["controller",D+S.component.module_file,"controller"],["scope",D+"scope.json","scope"],["inactive_binding",D+"run-binding.inactive.json","inactive"]]){eq(records[path],R(S.component[key]),"host native pin "+key);eq(records[path],R(NI.selected[ik]),"author native pin "+key);}
for(const f of ["base_commit","root_host_review","fresh_carrier_clearance"])eq(A[f],null,"current host unbound "+f);
eq(A.state,"INACTIVE_SOURCE_ONLY","inactive activation");
for(const [k,v]of Object.entries(S.future))eq(v,null,"future source "+k);
for(const f of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","parent_authority_status","parent_root_admission_record","parent_independent_review_record","host_parent_validation_record","input_root","runtime_root","whole_current_carrier_custody"])eq(B[f],null,"native future binding "+f);
const p=S.parent,originals={};for(const [k,v]of Object.entries(I.originals))originals[k]=U.parseLosslessJSON(auth(v,"original "+k)).value;
const e7=originals["stage-results/07-compile.json"],e8=originals["stage-results/08-replay.json"],e9=originals["stage-results/09-audit.json"];
eq([e7.status,e8.status,e9.status],["PASS","PASS","FAILED"],"genuine past outcomes");
eq([e9.context_after,e9.process,e9.observed_axioms],[null,null,null],"unavailable failed-stage observations remain NULL");
const projection=Object.fromEntries(Object.entries(e8.context_after).map(([k,v])=>[k,R(v)]));
eq(projection,p.context_records,"all89 inputs join actual post08 bytes");
eq(Object.fromEntries(Object.entries(Q.original_context_projection).map(([k,v])=>[k,R(v)])),projection,"native and host original89 equal");
eq([Object.keys(projection).length,Object.keys(projection).filter(k=>k.endsWith(".olean")).length],[89,34],"genuine89 files and34 objects");
const OI=JSON.parse(auth(I.original_index,"original64 index"));eq(OI.count,64,"64 originals");
const om=Object.fromEntries(OI.files.map(x=>[x.member,R(x.record)]));eq(om,p.native_original_records,"host64 originals");eq(Object.fromEntries(Q.original_files.map(x=>[x.member,R(x.record)])),om,"native64 originals");
eq(p.artifact,{id:17969286790,bytes:5356322182,sha256:"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"},"sole current356 primary");
eq([p.regular_files,p.payload_files],[1756,1755],"complete current inventory count");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])eq(p[k],Q.original356.execution[k],"exact parent "+k);
const root=JSON.parse(sources[p.root_admission_file]);eq(records[p.root_admission_file],p.root_admission_record,"Root86b authority");eq(records[p.peer_admission_file],p.independent_review_record,"peer7714 authority");
eq(root.authority_status,"ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING","prior authority limited to completed prefix");
eq([root.accepted_module_count,root.accepted_full_endpoint_count,root.accepted_explicit_arguments,root.accepted_native_stages,root.whole_batch_accepted],[2,4,42,6,false],"no old whole-batch promotion");
eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"same1200 group");eq(S.native_prior_debits,{wall_seconds:1000,cpu_seconds:894},"same measured debits");eq(S.native_group_caps,Q.native_group_caps,"native group equality");eq(S.native_prior_debits,Q.prior_native_costs,"native debit equality");eq(S.native_limits,Q.limits,"all native limits equality");
eq([S.native_limits.virtual_memory_bytes,S.native_limits.per_audit_wall_seconds,S.native_limits.threads],[8589934592,60,1],"8GiB60second1thread");
eq([S.limits.parent_max_archive_bytes,S.limits.parent_expanded_bytes,S.limits.collection_total_bytes],[10737418240,10737418240,12884901888],"finite10/10/12GiB outer custody");
eq(S.runtime,Q.runtime,"exact current runtime");eq([S.runtime.regular_file_count,S.runtime.current_runtime_provider_requests],[4672,0],"4672 runtime and no runtime provider");
eq([S.counts.input_files,S.counts.source_compiles,S.counts.object_replays,S.counts.full_audits,S.counts.explicit_arguments,S.counts.native_stages],[156,0,0,1,18,1],"direct156; only full18 audit");
eq(S.component.native_counts,Q.counts,"exact component scope");eq([Q.input_contract.total_files,Q.input_contract.runtime_zip_files],[156,0],"runtime outside156 selected input");eq([S.output_raw_contract.native_success_files,S.output_raw_contract.separate_host_binding_files],[19,2],"19 native plus2 separate original bindings");
const T=sources[S.transport.path],RT=sources[S.runtime_helper.path];eq(records[S.transport.path].computed_git_blob,"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","literal guarded transport");eq(records[S.runtime_helper.path].computed_git_blob,"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","literal exact runtime extractor");
const snippets=[
['changed == {w["active_path"]:"A",w["activation_path"]:"M"}',"two-path activation"],
['== [source["source_commit"],activation["base_commit"]]','sole parent'],
['identity(h.git(workspace,["show",activation["base_commit"]+":"+path]))','all sources fixed in clean base'],
['component.load_spec()','native source validation'],
['set(members) == {prefix+name for name in files}|{bname}','whole parent member bijection'],
['self.stream_member(archive,members[prefix+name],files[name],destination)','whole authentication of all1755 payloads'],
['len(selected) == 153','exact89+64 selection'],
['actual == set(self.input_records) and len(actual) == 156','all actual156 input files'],
['"child/evidence/original18-remaining3-acceptance.json" not in files','no invented prior acceptance'],
['self.component.check_binding(binding,self.scope)','native binding argument order'],
['native_record(self.spec["parent"]["root_admission_record"])','genuine Root binding'],
['native_record(self.spec["parent"]["independent_review_record"])','genuine peer binding'],
['native_record(self.parent_validation_record)','complete parent receipt binding'],
['whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])','whole carrier protected separately'],
['gate=self.component.Original18OldestAuditResume(self.scope,self.scope_raw,binding,raw)','four native constructor arguments'],
['gate.close_receipt(failure)','failure originals preserved'],
['failure is None and not gate.export_errors','export error rejects admission'],
['helper.scope,helper.g=self.scope,self.g','runtime dependency initialization'],
['helper.counts={"runtime_archive_endpoint_request_attempts":0}','runtime no request'],
['helper.extract_runtime(target)','literal runtime extraction'],
['os.rename(path,target)','no duplicate input/child serialization'],
['total <= spec["limits"]["collection_total_bytes"]','finite complete custody bound'],
['"UNVERIFIED_DIAGNOSTIC_BYTES"','failed byte custody qualified'],
['"native_acceptance_claimed_by_collector":False','collection is not proof admission'],
['"optional_companion_selected":False','single primary only']];
for(const [t,n]of snippets)has(H,t,n);
ok(!/^    def (?:acquire|response_parent|current_job|stream_member|zip_members)\(/m.test(H),"no guarded provider method replacement");
has(T,'self.counts["parent_archive_endpoint_requests"] == 0',"one guarded archive endpoint");const response=T.slice(T.indexOf("    def response_parent("),T.indexOf("    def acquire("));eq((response.match(/self\\.counts\\["parent_storage_transfers"\\] = 1/g)||[]).length,1,"one storage transfer inside the already guarded acquisition");has(response,'require(self.counts["parent_archive_endpoint_requests"] == 0',"the shared endpoint guard dominates storage transfer");has(RT,'regular == rt["regular_file_count"] == 4672',"complete exact runtime inventory");
for(const f of Q.host_parent_validation_contract.required_fields)has(H,'"'+f+'"',"native-required parent field "+f);
eq([S.host_binding_export.maximum_files,S.host_binding_export.native_raw_members_added,S.host_binding_export.original_bytes_rewritten,S.host_binding_export.missing_originals_synthesized,S.host_binding_export.provider_requests,S.host_binding_export.native_processes],[2,0,0,0,0,0],"binding exports original bytes only");
for(const pin of [records[P.controller].computed_git_blob,records[P.spec].computed_git_blob])has(Y,pin,"workflow source pin "+pin);
for(const t of ["fetch-depth: 2","persist-credentials: false","cancel-in-progress: false","ulimit -v 8388608","compression-level: 0","include-hidden-files: true","if-no-files-found: error"])has(Y,t,"workflow "+t);
eq((Y.match(/uses: actions\/upload-artifact@v4/g)||[]).length,1,"one primary upload");eq((Y.match(/GH_TOKEN:/g)||[]).length,1,"token scoped to single intake");
eq(I.operations,{provider_archive_requests:0,original_log_requests:0,native_invocations:0,author_checker_reruns:0,historical_suite_reruns:0},"no duplicate originals or native work");
return{schema:"p196-root179-oldest-audit-host-independent-result-v1",status:"PASS_SOURCE_ONLY_CURRENT_AUDIT_NOT_EXECUTED",check_count:checks.length,checks,selected:records,parent:p.artifact,scope:S.counts,remaining_native_budget:{wall_seconds:200,cpu_seconds:306},native_author_index:I.native_author_index.record,reviewer:"Root179",authorship:"Root independently reviewed Strip outer host. CurrentGaps authored the literal native component; ZeroGap separately reviews it.",current_run:null,current_native_admission:false,p196:"UNRESOLVED",qualification:"Whole source/inverse/interface review only. Actual Python syntax/import gates and native full18 audit remain unexecuted. Existing Lean results and original acquisitions were not repeated."};
}