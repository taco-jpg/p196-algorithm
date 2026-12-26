"use strict";
function bindSevenAncestorDescriptor(template,reviewFile,carrierObservation,U){
 const need=(p,c)=>{if(!p)throw Error(c);},stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b);
 need(template.schema==="p196-r95-original-standalone-module-intake-v1"&&template.status==="PENDING_ORIGINAL_BYTE_INTAKE","PENDING_TEMPLATE_REQUIRED");
 const bytes=U.utf8encode(reviewFile.content),DS=makeStreamingDigests(),h=DS.gitCreate(bytes.length);DS.update(h,bytes);
 need(bytes.length===reviewFile.bytes&&U.sha256(bytes)===reviewFile.sha256&&DS.finish(h)===reviewFile.git_blob&&reviewFile.api_git_blob===reviewFile.git_blob,"COMPLETE_PUBLISHED_REVIEW_IDENTITY");
 need(/^[0-9a-f]{40}$/.test(reviewFile.commit)&&typeof reviewFile.path==="string"&&reviewFile.path.length>0,"IMMUTABLE_REVIEW_LOCATOR");
 const r=JSON.parse(reviewFile.content),t=JSON.parse(JSON.stringify(template));
 need(r.schema==="p196-seven-ancestor-original-byte-intake-review-v1"&&r.status==="ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"&&r.checks_failed===0&&Array.isArray(r.blockers)&&r.blockers.length===0&&r.checks.length===r.checks_passed&&r.checks.every(x=>x.status==="PASS"),"GENUINE_SUCCESSFUL_INTAKE_REQUIRED");
 need(r.original_module===t.expected.module&&r.accepted_endpoint_count===4&&r.original.run_id===t.expected.run_id&&r.original.head_sha===t.expected.source_commit&&eq(r.full_public_types,t.expected_full_public_types)&&eq(r.observed_axioms,t.expected_observed_axioms),"EXACT_MODULE_AND_THEOREM_BINDINGS");
 need(r.source.bytes===t.expected.source.bytes&&r.source.sha256===t.expected.source.sha256&&r.source.git_blob===t.expected.source.git_blob&&r.audit.bytes===t.expected.audit.bytes&&r.audit.sha256===t.expected.audit.sha256&&r.audit.git_blob===t.expected.audit.git_blob,"SOURCE_AUDIT_IDENTITY");
 need(r.object.bytes===1325736&&r.object.sha256==="abddd9ff421e8b36dbb9f9fe1f2971c8ee0ac8d2ed71b371eb85a0a281a9e676"&&/^[0-9a-f]{40}$/.test(r.object.git_blob),"ACTUAL_OBJECT_IDENTITY");
 need(r.archive.storage_schema==="p196-seven-ancestor-chunk-only-storage-v1"&&r.archive.bytes===8296168&&r.archive.sha256==="59abfa0b943f42fcaf3bb835185bb084f33bbac4be370d9dc752847dfeddae78"&&r.archive.path===null&&r.archive.git_blob===null&&r.archive.whole_blob_status==="ABSENT"&&/^[0-9a-f]{40}$/.test(r.archive.computed_git_blob),"HONEST_CHUNK_ONLY_ARCHIVE");
 need(r.carrier.commit===r.archive.commit&&carrierObservation&&carrierObservation.carrier_commit===r.carrier.commit,"ACTUAL_CARRIER_OBSERVATION");
 need(r.new_native_calls===0&&r.accepted_proof_reexecutions===0&&r.new_mathematical_credit===0&&r.trace===null&&r.canonical_replay_key===null&&eq(r.original_artifact_acquisitions,{prior:0,current:1,total:1}),"NO_REEXECUTION_OR_FABRICATED_KEY");
 const member=x=>Object.fromEntries(["member","bytes","sha256","git_blob","crc32"].map(k=>[k,x[k]]));
 t.status="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED";t.original_artifact_metadata.raw_payload_status="VERIFIED_ORIGINAL_BYTES";t.archive=r.archive;
 for(const key of ["manifest","accepted_module","object","dependency_context","run_identity","native_result","cohort_receipt"])t[key]=member(r[key]);
 t.source_member=member(r.source);t.audit_member=member(r.audit);
 for(const key of ["stage_receipts","stage_logs","stage_started"])t[key]=r[key].map(member);
 need(eq(t.stage_receipts.map(x=>({member:x.member,sha256:x.sha256})),t.original_receipt_digest_expectations),"EXACT_THREE_ORIGINAL_RECEIPTS");
 t.intake_review={commit:reviewFile.commit,path:reviewFile.path,bytes:reviewFile.bytes,sha256:reviewFile.sha256,git_blob:reviewFile.git_blob,local_file:"original-seven-ancestor-intake-review.json"};
 t.original_artifact_acquisitions=r.original_artifact_acquisitions;t.actual_carrier_observation=carrierObservation;
 t.qualification="The exact original bytes and three original native receipts were independently verified and the complete intake report is published. This reuses the original accepted full4; no new proof was executed. Stored whole-ZIP path/blob and standalone trace/key remain null.";
 return t;
}
