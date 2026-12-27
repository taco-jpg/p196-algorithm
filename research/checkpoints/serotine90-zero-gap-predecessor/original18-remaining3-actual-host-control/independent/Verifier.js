function reviewRemainingThreeActualHostControlSource(D,U) {
"use strict";
const checks=[],req=(v,label)=>{if(!v)throw Error(label);checks.push(label);};
const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const id=raw=>U.rawIdentity(U.utf8Encode(raw,33554432));
const eq=(a,b)=>U.equalLosslessValues(a,b);
function auth(x,label){req(x&&typeof x.raw==="string",label+" complete literal body");U.assertIdentity(id(x.raw),norm(x.record),label);checks.push(label+" authenticated bytes");return x.raw;}
function contains(body,fragments,label){req(fragments.every(s=>body.includes(s)),label);}
function resolve(obj,path){let v=obj;for(const k of path.split(".")){if(v===null||v===undefined||!Object.hasOwn(v,k))throw Error("Absent selected schema field "+path);v=v[k];}return v;}
req(D.schema==="p196-remaining3-actual-host-control-independent-source-input-v1","Independent source-only input schema");
const A=JSON.parse(auth(D.author_index,"Sole author index"));
const I=JSON.parse(auth(D.author_input,"Complete author source input"));
auth(D.byte_utility,"Shared lossless byte utility");
req(eq(D.byte_utility,I.byte_utility),"Source input preserves exact byte utility");
const authorCode=auth(D.author_checker,"Author source checker"),authorResult=auth(D.author_result,"Author source result");
const authorReview=JSON.parse(auth(D.author_review,"Author review"));
const history=JSON.parse(auth(D.checker_history,"Author checker-only history"));
const reproduced=auth(D.author_reproduction.result,"One saved author reproduction");
req(D.author_reproduction.count===1&&D.author_reproduction.byte_exact===true&&reproduced===authorResult,"Author211 reproduced exactly once; no replay inside this checker");
req(eq(D.author_reproduction.checker,D.author_checker.record)&&eq(D.author_reproduction.input,D.author_input.record)&&JSON.parse(authorResult).check_count===211,"Author reproduction tied to exact source and complete input");
req(D.author_index.record.computed_git_blob==="e94be5d6bb3ced51adc8f29d494511087f621939","Sole exact author consolidation");
req(A.source_checks.verifier.computed_git_blob===D.author_checker.record.computed_git_blob&&A.source_checks.input.computed_git_blob===D.author_input.record.computed_git_blob&&eq(A.source_checks.result,D.author_result.record),"All author check locators joined");
req(history.kind==="CHECKER_ONLY_TEXT_BOUNDARY_CORRECTION_NO_RUNTIME_CHANGE"&&history.actual_target_invocations===0&&history.synthetic_target_invocations===0,"Recorded earlier whitespace correction stays checker-only");
const selectedPins={verifier:"79f31149b2b7a497115e3fe21960693709857d1b",binding_decoder:"0e7554e5d588f9d0cbac72391b7169cdeb816ef5",template:"e06cd4fc39364193796d227b90ea15daea6de77e",decoder_template:"920d8a2645a64ea7b95269a2a18ae3234b45e9d4",contract:"e69cb2ae7ad0a3a6cb94de5689a603436101e5d8",inverse:"049a0ffff91addbba4e84cd41726b9dd4a27fcbf"};
const bodies={};
for(const [k,pin]of Object.entries(selectedPins)){bodies[k]=auth(I.selected[k],"Selected "+k);req(I.selected[k].record.computed_git_blob===pin,"Exact selected "+k+" pin");}
const V=bodies.verifier,B=bodies.binding_decoder,T=JSON.parse(bodies.template),DT=JSON.parse(bodies.decoder_template),C=JSON.parse(bodies.contract),F=JSON.parse(bodies.inverse);
const oldV=auth(I.baseline_verifier,"Historical host verifier"),oldB=auth(I.baseline_binding_decoder,"Historical decoder");
const oldInput=JSON.parse(auth(I.baseline_actual352_input,"Whole original historical352 input"));
const H=auth(I.producer.host,"Whole current producer host"),S=JSON.parse(auth(I.producer.spec,"Whole current producer specification")),W=auth(I.producer.workflow,"Whole current workflow"),N=JSON.parse(auth(I.producer.inactive,"Whole current inactive activation"));
auth(I.producer.root_source_review,"Prior independent host source review");auth(I.producer.host_peer_index,"Prior independent host index");
req(I.producer.host.record.computed_git_blob==="10d55ad4a6961cbcbe0646502c0c8a0d7ad85ef7"&&I.producer.spec.record.computed_git_blob==="e0c10ee8dc97df1f5ebffbbf8b98369a697d6cba"&&I.producer.workflow.record.computed_git_blob==="f8523b6343f5ca0bc253f330115292eaa87ea5bc","Current producer selection stays exact");
req(I.baseline_verifier.record.computed_git_blob==="402940043d7615e859f396dd5e1596f2e469d0fb"&&I.baseline_binding_decoder.record.computed_git_blob==="dd5ab8b8ed55a02dc1694733b35572ba9d680a4d","Exact historical source baseline retained without invoking it");
req(F.pairs.length===5&&F.counts.source_successors===2&&F.counts.whole_creations===3,"Two exact source successors and three whole creations");
let stageCount=0,positionCount=0;
for(const pair of F.pairs){
 U.assertIdentity(id(pair.before.raw),norm(pair.before.record),"pair before");
 U.assertIdentity(id(pair.after.raw),norm(pair.after.record),"pair after");
 let forward=pair.before.raw;
 for(const st of pair.stages){
  U.assertIdentity(id(forward),norm(st.before),"stage before");
  if(!eq(st.positions,[...st.positions].sort((a,b)=>a-b))||new Set(st.positions).size!==st.positions.length)throw Error("Unordered or repeated inverse position");
  for(const pos of [...st.positions].reverse()){
   if(!Number.isSafeInteger(pos)||pos<0||forward.slice(pos,pos+st.old.length)!==st.old)throw Error("Wrong forward inverse span");
   forward=forward.slice(0,pos)+st.new+forward.slice(pos+st.old.length);
  }
  U.assertIdentity(id(forward),norm(st.after),"stage after");stageCount++;positionCount+=st.positions.length;
 }
 req(forward===pair.after.raw,"Complete forward reconstruction "+pair.path.split("/").pop());
 let reverse=pair.after.raw;
 for(const st of [...pair.stages].reverse()){
  U.assertIdentity(id(reverse),norm(st.after),"reverse stage before");
  for(let j=st.positions.length-1;j>=0;j--){
   const pos=st.positions[j]+j*(st.new.length-st.old.length);
   if(reverse.slice(pos,pos+st.new.length)!==st.new)throw Error("Wrong reverse inverse span");
   reverse=reverse.slice(0,pos)+st.old+reverse.slice(pos+st.new.length);
  }
  U.assertIdentity(id(reverse),norm(st.before),"reverse stage after");
 }
 req(reverse===pair.before.raw,"Complete reverse reconstruction "+pair.path.split("/").pop());
}
req(stageCount===34&&positionCount===36&&eq(F.counts,{pairs:5,source_successors:2,whole_creations:3,stages:34,positions:36}),"Exact5/34/36 complete bidirectional inverse");
req(F.pairs[0].before.raw===oldV&&F.pairs[0].after.raw===V&&F.pairs[1].before.raw===oldB&&F.pairs[1].after.raw===B,"Inverse source endpoints match immutable selected bodies");
req(F.pairs.slice(2).every(p=>p.before.raw==="")&&F.pairs[2].after.raw===bodies.template&&F.pairs[3].after.raw===bodies.decoder_template&&F.pairs[4].after.raw===bodies.contract,"Three template/contract creations retain complete bodies");
req(F.pairs[1].stages.length===8&&F.pairs[1].stages.reduce((n,s)=>n+s.positions.length,0)===9,"Decoder has only eight declared namespace/strict-field edits");
const cfg=S.host_binding_export,members=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];
req(eq(cfg.members,members)&&cfg.schema==="p196-remaining3-host-original-component-bindings-export-v1"&&cfg.prefix==="REMAINING3_HOST_BINDING"&&cfg.first_transfer_id===8700000000,"Exact producer export namespace, members and transfer base");
req(cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20&&cfg.maximum_files===2,"Exact finite producer export resource contract");
req(Math.ceil(cfg.per_file_bytes/cfg.chunk_raw_bytes)*2+5<=180,"Decoder180 frame cap accommodates both complete bounded files");
req(cfg.chunk_raw_bytes%3===0&&cfg.chunk_raw_bytes/3*4===cfg.chunk_base64_bytes,"Raw and canonical base64 chunk sizes agree");
for(const field of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])req(cfg[field]===0,"Literal producer zero "+field);
contains(H,['"native_raw_members_added": 0','"native_acceptance_claimed": False','"original_bytes_rewritten": 0','"missing_originals_synthesized": 0','"provider_requests": 0, "native_processes": 0'],'Producer constructs genuine report counter and zero extra actions');
contains(B,['expected.require_both===true','files.length===2&&incomplete.length===0&&reports.length===1','report.native_raw_members_added===0','report.native_acceptance_claimed===false','report.original_bytes_rewritten===0','report.missing_originals_synthesized===0','report.provider_requests===0','report.native_processes===0'],'Strict decoder requires exact genuine completed report with all zero extras');
req(!B.includes("report.native31_members_added")&&oldB.includes("report.native31_members_added===0"),"Concrete historical strict-field defect removed only in successor");
const oldReport=JSON.parse(oldInput.binding_decoder.body).reports[0].report;
req(Object.hasOwn(oldReport,"native_raw_members_added")&&oldReport.native_raw_members_added===0&&!Object.hasOwn(oldReport,"native31_members_added"),"Retained original historical report independently confirms field spelling");
contains(B,['native31_files_added:0','native_acceptance:false','missing_bytes_synthesized:0'],'Legacy decoded zero counter stays separate and truthful');
contains(V,['bindings.native31_files_added===0','exportReport.native_raw_members_added===0'],'Host control checks both distinct counters in their actual layers');
contains(B,['v.transfer_id-8700000000','v.member===members[slot]','slot>=0&&slot<2','!transfers.has(v.transfer_id)','transfers.has(v.transfer_id)','t.complete===null'],'Fixed slot identity, no duplicates or unordered transfer frames');
contains(B,['v.run_id===String(expected.run_id)','v.attempt===String(expected.attempt)','report.run_id===String(expected.run_id)','report.attempt===String(expected.attempt)'],'Environment-string execution fields align with Python exporter');
contains(H,['"run_id": os.environ.get("GITHUB_RUN_ID")','"attempt": os.environ.get("GITHUB_RUN_ATTEMPT")','transfer = cfg["first_transfer_id"] + ordinal'],'Producer environment values and transfer arithmetic match decoder');
contains(B,['Number.isSafeInteger(expected.run_id)&&expected.run_id>0&&expected.attempt===1','33554432','U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record)'],'Decoder requires a genuine externally bound complete original LOG');
contains(B,['frameBytes<=4194304&&frameCount<=180','r.bytes>0&&r.bytes<=1048576','v.chunks===Math.ceil(r.bytes/12288)','v.base64.length<=16384','U.decodeCanonicalBase64(v.base64)','bytes.length===wanted','total<=2097152'],'Bounded canonical base64 chunks and exact complete sizes');
contains(B,['v.index>=0&&v.index<t.begin.chunks','v.count===t.begin.chunks&&!t.chunks.has(v.index)','equal(header,t.begin)','t.chunks.size===t.begin.chunks','raw.set(b,offset)','offset===raw.length','U.assertIdentity(record,normalize(t.begin.record)'],'All chunk indices, COMPLETE headers and whole raw hashes join');
contains(B,['original.replace(/^\\uFEFF/,"")','U.equalBytes(U.utf8Encode(body),raw)','U.parseLosslessJSON(body)'],'LeadingBOM parsing leaves original identity intact; decoded binding bytes remain exact lossless JSON');
contains(B,['Object.keys(report.files).sort()','for(const file of files)U.assertIdentity(file.record,normalize(report.files[file.member])','report.missing_originals.length===0','report.export_errors.length===0'],'Strict report membership equals both complete original file identities');
contains(V,['exportReport.schema==="p196-remaining3-host-original-component-bindings-export-v1"','String(exportReport.run_id)===String(e.run_id)','String(exportReport.attempt)==="1"','Object.keys(exportReport.files).sort()','norm(exportReport.files[member])'],'Host control independently joins report schema/current execution/member bytes');
contains(H,['record = new_json(out / cfg["receipt"], report, out)','"record": record, "report": report'],'Producer report receipt identity is metadata, not a raw receipt export');
contains(V,['binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM"'],'No reserialized report falsely claimed as original bytes');

const nativeMembers=[];
for(let n=1;n<=9;n++){
 const name=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];
 nativeMembers.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
 for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+name+"/"+leaf);
}
for(const phase of ["before","after"]){
 const name="compiler-"+phase+"-native";nativeMembers.push(name+".json");
 for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+name+"/"+leaf);
}
nativeMembers.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json");nativeMembers.sort();
req(nativeMembers.length===70&&new Set(nativeMembers).size===70,"Independently enumerated nine native bundles plus two compiler bundles and six receipts");
req(eq(nativeMembers,S.output_raw_contract.success_native_members.slice().sort())&&eq(nativeMembers,C.originals.success_native_members.slice().sort()),"Complete native70 names agree with producer and output contract");
req(members.every(n=>!nativeMembers.includes(n))&&C.originals.binding_count===2&&C.originals.total_distinct_success_files===72,"Both current host bindings remain outside native70");
contains(V,['native.files.length>0&&native.files.length<=70','e.terminal_outcome!=="SUCCESS"||native.files.length===70','new Set(rawNames).size===rawNames.length','rawNames.every(x=>spec.output_raw_contract.success_native_members.includes(x))','spec.output_raw_contract.success_native_members.slice().sort()'],'Host success requires exact70 names; partial failure cannot spoof complete membership');
contains(V,['native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0','native.raw_bytes===native.files.reduce','Number.isSafeInteger(native.chunk_records)'],'Raw decoder counts and incomplete/error states stay enforced');
contains(V,['bindings.files.length===2&&bindings.incomplete.length===0','U.rawIdentity(U.utf8Encode(f.body))','v.source_commit===e.source_commit&&v.base_commit===e.base_commit&&v.run_id===e.run_id&&v.job_id===e.job_id&&v.attempt===1'],'Both original bindings authenticate whole bytes and exact actual job identity');
contains(V,['v.workflow_name===spec.workflow.name&&v.job_name===spec.workflow.job_key&&v.root_input_review===a.root_host_review'],'Displayed job versus component job key remains intentional and correctly joined');
contains(H,['workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"]','root_input_review=self.source["root_host_review"]'],'Current original binding constructor emits those exact fields');
req(C.scope.modules===3&&C.scope.full_endpoints===5&&C.scope.arguments===60&&C.scope.native_stages===9&&eq(C.scope.prior_debits,{wall_seconds:662,cpu_seconds:605})&&eq(C.scope.cumulative_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"No mathematical scope or prior cumulative budget expansion");
const declaredSourcePaths=S.source_files.map(x=>x.path),sourceSet=new Set(declaredSourcePaths);
req(declaredSourcePaths.length===107&&sourceSet.size===107,"107 distinct literal dependency source paths");
req(S.source_files.every(r=>typeof r.path==="string"&&!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||x==="")&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256)),"All107 source declarations carry safe exact paths and byte identities");
req(sourceSet.has(S.parent.root_custody_review_file),"Current scoped352 Root custody input already belongs to107");
for(const key of ["controller_path","spec_path","inactive_path"]){req(!sourceSet.has(S.workflow[key]),"Distinct additional control path "+key);sourceSet.add(S.workflow[key]);}
req(sourceSet.size===110&&C.scope.source_paths===110,"Exact107 dependencies plus3 producer controls equals110");
contains(H,['records = {w["controller_path"]: own, w["spec_path"]: identity(raw), w["inactive_path"]: inactive_record}','for row in spec["source_files"]','records[row["path"]] = actual','records[spec["parent"]["root_custody_review_file"]] = review_record','"selected_files": len(source["source_records"])'],'Source marker count is generated from the authenticated complete map');
const schemaPaths=[...new Set([...V.matchAll(/\bspec((?:\.[A-Za-z_][A-Za-z_0-9]*)+)/g)].map(m=>m[1].slice(1).replace(/\.(includes|slice)$/,"")))].sort();
for(const path of schemaPaths){resolve(S,path);checks.push("Concrete verifier specification path "+path);}
req(schemaPaths.length===12,"Complete statically selected specification path set");
const fields=[...new Set([...V.matchAll(/\bI\.([A-Za-z_][A-Za-z_0-9]*)/g)].map(m=>m[1]))].sort();
req(fields.every(k=>Object.hasOwn(T,k))&&eq(fields,Object.keys(T).sort()),"Every actual-host input access has an explicit template field");
req(eq(Object.keys(T.execution).sort(),["attempt","base_commit","job_id","run_id","source_commit","terminal_outcome"])&&Object.values(T.execution).every(v=>v===null),"All six current execution fields remain unbound");
for(const key of ["terminal_jobs","activation","fresh_clearance","original_log","native_decoder","binding_decoder","artifacts_metadata_original"])req(T[key].body===null&&T[key].record===null,"Genuine current envelope remainsNULL "+key);
for(const key of ["activation_delta","artifacts_metadata","current_output_archive_body_requests","current_output_archive_bodies_held","original_log_acquisition_requests"])req(T[key]===null,"Unobserved current control remainsNULL "+key);
for(const [key,producer]of [["host_source","host"],["host_spec","spec"],["host_workflow","workflow"],["root_source_review","root_source_review"]])req(T[key].body===I.producer[producer].raw&&eq(norm(T[key].record),norm(I.producer[producer].record)),"Fixed template body remains exact "+key);
req(DT.log===null&&DT.expected.source_commit===null&&DT.expected.run_id===null&&DT.expected.attempt===null&&DT.expected.log_record===null&&DT.expected.require_both===true,"Strict decoder template has no invented execution or fixture");
req(DT.prefix===cfg.prefix&&DT.first_transfer_id===cfg.first_transfer_id&&DT.actual_or_synthetic_invocations===0,"Decoder template namespace and zero invocation qualification");
contains(V,['jobs.total_count===1&&jobs.jobs.length===1','job.status==="completed"','["success","failure"].includes(job.conclusion)','job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit','job.head_branch===spec.branch'],'Only one exact terminal job and owned research branch');
contains(V,['job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name','for(const n of [2,3,5,6])','x.number===4'],'Displayed workflow/job and literal source/custody step numbers');
contains(V,['a.state==="ROOT_BOUND_ONE_CURRENT352_PRIMARY_FOR_REMAINING3"&&a.base_commit===e.base_commit','a.root_host_review===norm(I.root_source_review.record).computed_git_blob','a.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob'],'Actual activation joins clean base, exact Root review and fresh carrier clearance');
contains(V,['I.activation_delta.length===2','x.path===spec.workflow.active_path&&x.before===null','x.path===spec.workflow.activation_path','x.before.sha==="ab792e63ca6808caaec6aedf4abdd597b8cb82b8"'],'Exact two-path activation with original inactive body');
req(N.base_commit===null&&N.root_host_review===null&&N.fresh_carrier_clearance===null&&N.state==="INACTIVE_SOURCE_ONLY","Saved original activation remains inactive");
req(S.parent.artifact.id===17966102054&&S.parent.artifact.bytes===3706539217&&S.parent.artifact.sha256==="354053b8e49b4b8b0a4541ec4990539ef57cc70c04b9ad2f16ff72860107fe6c","Whole current352 parent authority remains exact");
req(S.parent.root_custody_review==="b8db61b42b46baebf092da0e983f7a05cc9890fd"&&S.accepted352.independent_review==="cf1f10cdf346d8023c40f0c378651d79e0b5fc55","Previously admitted two-module prefix authority is retained without rerun");
req(S.parent.primary_payload_files===1260&&S.parent.regular_files===1261&&S.derived_archive.extract_whole349_copy===false,"Whole352 member closure and nested349 no-copy provenance remain literal");
req(S.forbidden_artifact_ids.includes(17964920078)&&S.forbidden_artifact_ids.includes(17951617177),"No historical349 or320 endpoint is introduced");
req(S.limits.parent_max_archive_bytes===5368709120&&S.limits.collection_total_bytes===10737418240&&S.native_limits.virtual_memory_bytes===8589934592,"Custody5GiB/10GiB bounds remain distinct from native8GiB");
req(S.component.native_group_caps.wall_seconds===1200&&S.component.native_group_caps.cpu_seconds===1200&&S.component.native_prior_debits.wall_seconds===662&&S.component.native_prior_debits.cpu_seconds===605,"No reset or change of remaining3 group/debit limits");
req(S.counts.accepted_dependency_compiles===0&&S.counts.accepted_dependency_replays===0&&S.counts.accepted_dependency_audits===0&&S.counts.canonical_ledger_entries_added===0,"No accepted-prefix native repetition or synthetic ledger credit");
contains(V,['native.original_log','bindings.original_log','"Both decoded streams use the same authenticated original LOG"'],'Native and binding decoder outputs stay joined to the same whole original LOG');
contains(V,['hits.length===1','source.value.selected_files===110','source.value.provider_requests===0','source.value.new_modules===3&&source.value.full_endpoints===5&&source.value.explicit_arguments===60'],'Unique genuine source marker binds current source and scope');
contains(V,['c.status==="COMPLETE_OUTPUT_INVENTORY"','c.files<=spec.limits.collection_file_limit','c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0','c.whole_current352_verified===true&&c.retained_compact320_verified===true'],'Host custody must be complete and authenticate both actual352 and local compact320');
contains(V,['c.request_counts.current_job_metadata_requests===1&&c.request_counts.parent_archive_endpoint_requests===1&&c.request_counts.parent_storage_transfers===1','c.native_acceptance===false'],'Exactly one original parent stream, no collector mathematics admission');
req(S.companion.enabled===false&&N.optional_companion_disabled===true&&!W.includes("Select bounded companion")&&!W.includes("compact-companion"),"Literal workflow contains no optional companion path");
contains(W,['include-hidden-files: true','if-no-files-found: error','name: original18-remaining3-retained352-'+'$'+'{{ github.run_id }}-'+'$'+'{{ github.run_attempt }}'],'Whole primary upload preserves hidden files and uses actual execution identity');
contains(V,['I.artifacts_metadata.total_count===1&&artifacts.length===1','!x.expired&&x.workflow_run.id===e.run_id&&x.workflow_run.head_sha===e.source_commit','primary.name==="original18-remaining3-retained352-"+e.run_id+"-"+e.attempt','primary.digest.slice(7)','"Artifact ID is "+primary.id'],'Single exact provider primary joins run/source and original upload receipt');
contains(V,['I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false','I.original_log_acquisition_requests===1','primary_binding_body:"ARTIFACT_ONLY"','object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED"'],'Current body custody and one-LOG accounting remain observed external requirements');
contains(V,['native_admission:false','NATIVE_ADMISSION_PENDING','output_manifest_body:"NO_OPTIONAL_SELECTION_MANIFEST_BY_REVIEWED_SOURCE"'],'Output control cannot grant native acceptance or invent absent companion bytes');
const codeRecords=new Map();
for(const r of [D.author_input,D.author_checker,D.author_result,D.author_review,D.checker_history,...Object.values(I.selected)])codeRecords.set(r.record.computed_git_blob,r);
req(A.publication.length===11&&A.publication_paths_including_index===12&&A.self_path.endsWith("/Index.json"),"Exact twelve-path author publication boundary");
for(const row of A.publication){
 const body=codeRecords.get(row.record.computed_git_blob);
 req(!!body&&eq(norm(body.record),norm(row.record))&&row.readback==="EXACT"&&row.path.startsWith(A.directory+"/"),"Complete published author body "+row.path.split("/").pop());
}
req(eq(authorReview.selected.verifier,I.selected.verifier.record)&&eq(authorReview.selected.binding_decoder,I.selected.binding_decoder.record)&&eq(authorReview.inverse,I.selected.inverse.record),"Final author review retains the exact selected sources and inverse");
req(D.authorship.reviewer==="/root/zero_gap_review"&&D.authorship.earlier_work.length>100,"Earlier plumbing/native-verifier authorship disclosed");
req(Object.values(D.operations).every(v=>v===0)&&D.current_execution===null&&D.current_originals===null&&D.current_native_admission===null,"No actual decoder, actual verifier, fixture, old suite, provider, native or ref action");
return {schema:"p196-remaining3-actual-host-control-independent-source-checks-v1",
 status:"PASS_SOURCE_ONLY_NO_SELECTED_CONTROL_INVOCATION",check_count:checks.length,checks,
 selected:{verifier:I.selected.verifier.record,binding_decoder:I.selected.binding_decoder.record,actual_template:I.selected.template.record,decoder_template:I.selected.decoder_template.record,inverse:I.selected.inverse.record},
 author_index:D.author_index.record,author211:{count:1,byte_exact:true,result:D.author_result.record},
 inverse_counts:{pairs:5,stages:stageCount,positions:positionCount},specification_paths:schemaPaths,
 scope:{source_paths:110,modules:3,endpoints:5,arguments:60,stages:9,native_originals:70,separate_bindings:2},
 native_admission:false,current_execution:null,operations:D.operations,authorship:D.authorship};
}
