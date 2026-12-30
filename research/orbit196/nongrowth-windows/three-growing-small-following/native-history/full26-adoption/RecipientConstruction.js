function receiveFull26Data(input,U) {
  const fail=m=>{throw new Error(m);};
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const roots={};
  for(const role of ["source","audit","actual","peer","receipt"]){
    const x=input[role]; if(!x||typeof x.body!=="string")fail("Missing complete "+role);
    const got=identity(x.body);if(!same(got,norm(x.record)))fail("Whole input identity "+role);
    roots[role]=got;
  }
  const peer=U.parseLosslessJSON(input.peer.body).value;
  const receipt=U.parseLosslessJSON(input.receipt.body).value;
  if(!same(roots.peer,norm(receipt.packet)))fail("Publication receipt packet identity");
  if(!Array.isArray(peer.files)||peer.files.length!==51||receipt.members.length!==51)fail("Member cardinality");
  const byPath=new Map(),records=[];
  for(const f of peer.files){
    if(typeof f.path!=="string"||f.path.startsWith("/")||f.path.includes("\\")||f.path.split("/").some(x=>x===""||x==="."||x==="..")||byPath.has(f.path))fail("Member path");
    const got=identity(f.content);if(!same(got,norm(f)))fail("Member identity "+f.path);
    byPath.set(f.path,{file:f,record:got});records.push({path:f.path,...got});
  }
  const receiptPaths=new Set();
  for(const r of receipt.members){
    if(receiptPaths.has(r.path)||!byPath.has(r.path)||!same(byPath.get(r.path).record,norm(r)))fail("Receipt member bijection "+r.path);
    receiptPaths.add(r.path);
  }
  for(const role of ["source","audit","actual"]){
    const suffix=role==="actual"?".json":".lean";
    const m=byPath.get("originals/"+roots[role].computed_git_blob+suffix);
    if(!m||m.file.content!==input[role].body)fail("Whole literal embedded "+role);
  }
  const get=path=>{const e=byPath.get(path);if(!e)fail("Missing member "+path);return e;};
  const textManifest=U.parseLosslessJSON(get("custody/ORIGINAL_TEXT_MANIFEST.json").file.content).value;
  const originalIds=new Set();
  for(const f of textManifest.files){
    if(!same(get(f.member).record,norm(f)))fail("Original occurrence "+f.member);
    originalIds.add(f.git_blob);
  }
  if(textManifest.files.length!==46||originalIds.size!==36||textManifest.unique_bodies!==36)fail("Original occurrence totals");
  const binaryManifest=U.parseLosslessJSON(get("custody/BINARY_MANIFEST.json").file.content).value;
  const encoded=[];
  for(const b of binaryManifest.files){
    const e=get(b.member);
    if(b.encoding!=="gzip-base64"||e.file.content.length!==b.base64_chars)fail("Encoded member metadata");
    const compressed=U.decodeCanonicalBase64(e.file.content,U.LIMITS.logical_record_bytes);
    if(U.encodeCanonicalBase64(compressed)!==e.file.content||!same(U.rawIdentity(compressed),norm(b.gzip)))fail("Canonical compressed custody "+b.member);
    encoded.push({member:b.member,text_record:e.record,compressed_record:norm(b.gzip),raw_object_record_reported:norm(b),recipient_inflated:false});
  }
  if(encoded.length!==4)fail("Own product custody count");
  return {
    schema:"p196-root179-full26-data-recipient-v1",
    status:"COMPLETE_DATA_CUSTODY_ONLY_EXISTING_ACCEPTANCE_REUSED",
    inputs:roots,member_count:records.length,members:records,
    original_text_occurrences:textManifest.files.length,unique_original_text_bodies:originalIds.size,
    encoded_binary_members:encoded,
    qualifications:{
      existing_native_result_reused:true,existing_independent_verdict_reused:true,
      member_text_and_compressed_encodings_authenticated:true,
      raw_object_decompression_performed:false,
      raw_binary_validation_authority:"Existing independent c2a7a76dd9a84b19d1d495d7d5cc4107a191be7e; recipient did not inflate raw products.",
      upstream_local_zip_receipt_preserved:true,recipient_local_zip_acquired_or_validated:false,
      no_omitted_original_reconstruction:true
    },
    operations:{
      byte_custody_construction:1,new_mathematical_proofs:0,
      lean_native_calls:0,actual_reader_calls:0,decoder_or_original_intake_calls:0,
      historical_source_gate_replays:0,historical_peer_gate_replays:0,
      runtime_or_support_binary_reads:0,provider_archive_requests:0,ref_mutations:0,ledger_mutations:0
    }
  };
}
