function verifyFourSavedRawProducts(carrier, originalMembers, U) {
  const observations=[];
  const check=(id,ok,detail)=>{observations.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+detail);};
  const norm=r=>({bytes:r.bytes,git:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const equal=(a,b)=>{a=norm(a);b=norm(b);return a.bytes===b.bytes&&a.git===b.git&&a.sha256===b.sha256;};
  check("raw_carrier_scope",carrier.schema==="manager365-allowed34-decoded-new-products-v1"&&carrier.status==="DATA_ONLY_FOUR_SAVED_NEW_PRODUCTS_DECODED","Producer365 DATA-only carrier schema/status.");
  check("raw_carrier_no_new_native",carrier.native_calls===0&&carrier.provider_original_intakes===0&&carrier.accepted_parent_object_reads===0&&carrier.theorem_admission===false,"Carrier reports only saved-new-product data processing, no admission.");
  const expected=new Map(originalMembers.map(x=>[x.path,x]));
  check("raw_exact_four_paths",expected.size===4&&carrier.members.length===4&&new Set(carrier.members.map(x=>x.path)).size===4&&carrier.members.every(x=>expected.has(x.path)),"Exactly the four original capsule gzip member paths.");
  const rows=[];let rawTotal=0,compressedTotal=0;
  for(const row of carrier.members){
    const original=expected.get(row.path);
    check("raw_transport:"+row.path,row.encoding==="base64"&&typeof row.body==="string","Canonical raw base64 transport; no decompression by reviewer.");
    const bytes=U.decodeCanonicalBase64(row.body);
    const record=U.rawIdentity(bytes);
    check("raw_original_identity:"+row.path,equal(record,original.identity)&&equal(record,row.identity),"Independent complete raw byte-count/Git/SHA256 match to original capsule and decoded carrier.");
    check("raw_compressed_join:"+row.path,equal(row.original_compressed_identity,original.compressed_identity),"Producer DATA decode references the exact previously authenticated compressed member.");
    check("raw_producer_attestations:"+row.path,row.bounded_decode===true&&row.original_product_equal===true&&row.deterministic_original_recompression_equal===true,"Retained producer365 assertions; reviewer independently verifies raw bytes, not a new gzip execution.");
    rawTotal+=record.bytes;compressedTotal+=original.compressed_identity.bytes;
    rows.push({path:row.path,record,compressed_record:row.original_compressed_identity,raw_body_held:true,reviewer_gzip_execution:false});
  }
  check("raw_exact_aggregate",rawTotal===249959&&compressedTotal===79677&&carrier.member_count===4&&carrier.total_raw_bytes===rawTotal&&carrier.total_compressed_bytes===compressedTotal,"Four raw products total249959B; original compressed total79677B.");
  return {schema:"p196-full34-independent437-raw-product-checks-v1",status:"PASS_FOUR_RAW_ORIGINAL_IDENTITIES",observations,rows,total_raw_bytes:rawTotal,total_compressed_bytes:compressedTotal,reviewer_gzip_executions:0,reviewer_native_calls:0,reviewer_provider_original_calls:0};
}
