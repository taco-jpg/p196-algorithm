function reviewOldestAuditActualControlIndependent(I,U){
const checks=[],N=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
function ok(v,n){checks.push({name:n,status:v?"PASS":"FAIL"});if(!v)throw Error(n);}
function eq(a,b,n){ok(stable(a)===stable(b),n);}
function identity(raw){return N(U.rawIdentity(U.utf8Encode(raw,33554432)));}
function auth(p,n){ok(p&&typeof p.raw==="string",n+" complete bytes");eq(identity(p.raw),N(p.record),n+" exact record");return p.raw;}
for(const [k,p]of Object.entries(I.selected))auth(p,"selected "+k);
for(const [k,p]of Object.entries(I.producers))auth(p,"producer "+k);
auth(I.utility,"literal byte utility");
const inv=JSON.parse(auth(I.inverse,"complete inverse"));
eq(inv.counts,{pairs:7,stages:38,positions:41},"inverse declared counts");let ns=0,np=0;
for(const p of inv.pairs){let raw=auth(p.before,p.path+" before");const before=raw,after=auth(p.after,p.path+" after");
for(const s of p.stages){eq(identity(raw),N(s.before),"stage before "+s.label);eq(s.offset_units,"UTF16_CODE_UNITS","exact offset unit");let next=raw;
for(const o of [...s.positions].sort((a,b)=>b-a)){eq(next.slice(o,o+s.old.length),s.old,"literal old span "+s.label);next=next.slice(0,o)+s.new+next.slice(o+s.old.length);}
eq(identity(next),N(s.after),"stage after "+s.label);let back=next;const loc=[...s.positions].sort((a,b)=>a-b).map((o,j)=>o+j*(s.new.length-s.old.length));
for(const o of loc.reverse()){eq(back.slice(o,o+s.new.length),s.new,"literal inverse span "+s.label);back=back.slice(0,o)+s.old+back.slice(o+s.new.length);}
eq(back,raw,"whole inverse "+s.label);raw=next;ns++;np+=s.positions.length;}
eq(raw,after,"whole result "+p.path);if(p.kind==="LITERAL_SUPPLIER_COPY")eq(before,after,"unchanged generic decoder");}
eq([inv.pairs.length,ns,np],[7,38,41],"full7/38/41 inverse");
const V=I.selected.verifier.raw,D=I.selected.binding_decoder.raw,T=JSON.parse(I.selected.template.raw),DT=JSON.parse(I.selected.decoder_template.raw),NT=JSON.parse(I.selected.native_decoder_template.raw),S=JSON.parse(I.producers.spec.raw),H=I.producers.host.raw,Q=JSON.parse(I.producers.scope.raw);
eq(N(I.selected.verifier.record).computed_git_blob,"98372479cfd2267eff80c64081c22a6b52fd7ac5","selected actual control");eq(N(I.selected.binding_decoder.record).computed_git_blob,"5a1dafb2fe6273ccc7271a06d81aedaf8e882d0a","selected original binding decoder");eq(N(I.selected.native_decoder.record).computed_git_blob,"f0b23dd08e96aaad9b3dd705396340ac211bfee1","literal already reviewed native decoder");
eq([N(I.producers.host.record).computed_git_blob,N(I.producers.spec.record).computed_git_blob,N(I.producers.workflow.record).computed_git_blob,N(I.producers.inactive.record).computed_git_blob],["0308853b93a74551021aabdc33bf173dd85cb0d0","a9e8247264858468b771513e954f2660f15f9950","ab957a79f2c8fa41c0e1120b3038a88ebb4c1386","cfdd0bfe47216052af17dad63d756ce65654ef7c"],"literal frozen producer");
eq(Object.keys(T).length,17,"exact17 control input fields");
function nulls(v,n){if(v&&typeof v==="object"){for(const[k,x]of Object.entries(v))nulls(x,n+"."+k);}else eq(v,null,"genuine future input NULL "+n);}
for(const [k,v]of Object.entries(T)){if(["host_spec","host_source","host_workflow"].includes(k)){const producer=I.producers[k==="host_spec"?"spec":k==="host_source"?"host":"workflow"];eq(v.body,producer.raw,"literal template body "+k);eq(N(v.record),N(producer.record),"literal template pin "+k);}else nulls(v,k);}
eq([DT.log,DT.expected.source_commit,DT.expected.run_id,DT.expected.attempt,DT.expected.log_record,NT.log,NT.options.expectedLog],[null,null,null,null,null,null,null],"decoder inputs unbound");eq(DT.expected.require_both,true,"both real bindings required");
eq([DT.prefix,DT.first_transfer_id],["OLDEST_AUDIT_HOST_BINDING",8800000000],"exact distinct current frame prefix");
eq(NT.options.expectedChunkBytes,32768,"literal native exporter32KiB chunks");eq(NT.success_count,19,"nineteen original native success files");
eq(NT.success_members,I.expected.native_success_members,"contract and decoder nineteen names");eq(new Set(NT.success_members).size,19,"nineteen unique native names");
const declared=V.match(/const expectedNativeMembers=(\[[^;]*\]);/);ok(!!declared,"explicit native name set");eq(JSON.parse(declared[1]),NT.success_members,"actual verifier exact19 names");
eq(S.output_raw_contract.native_success_files,19,"producer actual19");eq(S.output_raw_contract.separate_host_binding_files,2,"two external bindings");eq(S.counts.source_compiles,0,"zero source compile");eq(S.counts.object_replays,0,"zero replay");eq([S.counts.full_audits,S.counts.explicit_arguments,S.counts.native_stages],[1,18,1],"one actual full18 audit");
eq(S.native_prior_debits,{wall_seconds:1000,cpu_seconds:894},"prior native debit");eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"same1200 group");
for(const [text,name]of [
['jobs.total_count===1&&jobs.jobs.length===1','one actual job'],
['job.status==="completed"&&["success","failure"].includes(job.conclusion)','only actual terminal outcomes'],
['job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit','job execution identity'],
['I.activation_delta.length===2','exact two-path activation'],
['a.root_host_review===norm(I.root_source_review.record).computed_git_blob','source review identity'],
['a.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob','fresh clearance identity'],
['a.parent_artifact_id===17969286790','sole current parent identity'],
['native.files.length<=19&&(e.terminal_outcome!=="SUCCESS"||native.files.length===19)','failure cannot acquire full success count'],
['native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0','complete real exported originals'],
['v.parent_authority_status==="ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING"','past prefix and pending object stay distinguished'],
['bindings.files.find(f=>f.member===expected[0]).body===bindings.files.find(f=>f.member===expected[1]).body','identical direct-root binding bytes'],
['source.value.selected_files===14','correct producer source count14'],
['c.whole_current356_verified===true&&c.direct_runtime_cache_verified===true','complete whole356 and direct runtime custody'],
['c.request_counts.current_job_metadata_requests===1&&c.request_counts.parent_archive_endpoint_requests===1&&c.request_counts.parent_storage_transfers===1','one measured provider route'],
['I.artifacts_metadata.total_count===1&&artifacts.length===1','one primary only'],
['I.original_log.body.includes(primary.digest.slice(7))','primary digest joins genuine LOG'],
['I.original_log_acquisition_requests===1','one logical original acquisition'],
['native_admission:false,p196:"UNRESOLVED"','no native theorem admission in host control']
])ok(V.includes(text),name);
for(const [text,name]of [
['v.transfer_id-8800000000','only current binding transfer IDs'],
['slot>=0&&slot<2&&v.member===members[slot]','fixed transfer/member mapping'],
['!transfers.has(v.transfer_id)','duplicate BEGIN rejected'],
['!t.chunks.has(v.index)','duplicate chunk rejected'],
['t.complete===null','post-completion frames rejected'],
['v.status==="COMPLETE_ORIGINAL_BYTES"&&equal(header,t.begin)','complete header identical to BEGIN'],
['U.assertIdentity(record,normalize(t.begin.record),t.begin.member)','assembled original byte identity'],
['frameBytes<=4194304&&frameCount<=180','finite frame bounds'],
['total<=2097152','finite raw aggregate bound'],
['report.native_raw_members_added===0','actual producer zero-additions field'],
['native31_files_added:0','legacy result means zero additions'],
['missing_bytes_synthesized:0','no missing original synthesis']
])ok(D.includes(text),name);
ok(H.includes('cfg["prefix"] == "OLDEST_AUDIT_HOST_BINDING"')&&H.includes('cfg["first_transfer_id"] == 8800000000'),"decoder uses actual producer prefix and IDs");
ok(V.includes('NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM'),"report metadata is not reserialized as original bytes");
for(const x of Object.values(I.operations))eq(x,0,"author source input no actual or synthetic actions");
return{schema:"p196-root179-oldest-audit-actual-host-independent-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL_INPUTS_UNBOUND",check_count:checks.length,checks,selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.record])),producer:Object.fromEntries(Object.entries(I.producers).map(([k,v])=>[k,v.record])),native_success_originals:19,separate_original_bindings:2,actual_host_verifier_invocations:0,binding_decoder_invocations:0,native_decoder_invocations:0,synthetic_actual_invocations:0,native_admission:false,p196:"UNRESOLVED"};
}