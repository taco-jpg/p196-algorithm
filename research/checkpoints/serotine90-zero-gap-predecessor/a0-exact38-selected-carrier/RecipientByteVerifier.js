function verifyExact38SelectedTransport(I,U){
  "use strict";
  const checks=[],need=(ok,id)=>{checks.push({id,pass:!!ok});if(!ok)throw Error("Exact38 DATA custody: "+id);};
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
  const equal=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const authText=(w,expected,id)=>{const got=U.rawIdentity(U.utf8Encode(w.body,33554432));need(equal(got,norm(w.record)),id+".wrapper");need(equal(got,norm(expected)),id+".expected");return got;};
  need(I.schema==="p196-root179-a0-exact38-recipient-byte-input-v1","input.schema");
  const mr=authText(I.manifest,{bytes:25796,git_blob:"de66462727ca5863bc20f7bd3666f139082cc52a",sha256:"0c5f4a346709ccba56c208a220cb61a605104c930a29d5b2ca456cfbe74a365d"},"manifest");
  const dr=authText(I.decoder,{bytes:2741,git_blob:"d8f10ba4d9acfd180a8dffa2b8c71d71693fb823",sha256:"01593375693576ad70fb722315c68e3161dbf2b73dd2ba50a41f5b7b56351e9e"},"unchanged-python-source");
  const ur=authText(I.upstream_receipt,{bytes:1141,git_blob:"d96091d1b8fd271ba81d5eb4d6998d4c95b861ca",sha256:"db7521f6574e9f9e8031426f91d63943bbf8778668eaf7136dd8ca4c2f5b5989"},"upstream-receipt");
  U.parseLosslessJSON(I.manifest.body);U.parseLosslessJSON(I.upstream_receipt.body);
  const m=JSON.parse(I.manifest.body),upstream=JSON.parse(I.upstream_receipt.body);
  need(m.schema==="p196-exact38-selected-carrier-git-transport-manifest-v1"&&m.status==="ALL_PARTS_PUBLISHED_AND_LITERAL_READ_BACK","manifest.status");
  need(m.part_count===23&&m.parts.length===23&&I.parts.length===23&&m.raw_chunk_size===524288,"exact23-part-layout");
  need(m.source.bytes===11815226&&m.source.sha256==="5e7ed15394efb500783ee3f1419668308ec6c0569a7d4e777ff2a9914ccc14a6"&&m.source.git_blob==="e32e0ca6ac9549b7a3aa851c311b6982e840927f","complete.expected-identity");
  need(m.readbacks.length===23&&new Set(m.readbacks.map(r=>r.index)).size===23,"upstream.readback-complete-set");
  need(upstream.schema==="p196-exact38-git-transport-reassembly-receipt-v1"&&upstream.status==="PASS"&&equal(norm(upstream.manifest),mr),"upstream.exact-manifest-link");
  need(equal(norm(upstream.complete_zip),norm(m.source))&&upstream.parts===23&&upstream.canonical_base64===true,"upstream.exact-whole-byte-claim");
  need(upstream.native_calls===0&&upstream.original_reacquisitions===0&&upstream.materializer_executed===false&&upstream.R95_runtime_compatibility===false,"upstream.data-only-qualification");
  need(I.fetch_log.length===23&&new Set(I.fetch_log.map(r=>r.index)).size===23&&I.fetch_log.every(r=>r.status==="COMPLETE"&&r.attempt===1),"recipient.once-each-text-acquisition");
  const whole=new Uint8Array(m.source.bytes),records=[];let offset=0,totalText=0;
  for(let i=0;i<23;i++){
    const p=m.parts[i],w=I.parts[i],label="part."+i;
    need(p.index===i&&p.offset===offset&&p.file==="EXACT38_PART_"+String(i).padStart(3,"0")+".json",label+".exact-order-offset-filename");
    need(p.raw.bytes===(i===22?280890:524288)&&p.raw.bytes>0&&offset+p.raw.bytes<=whole.length,label+".finite-raw-length");
    need(I.fetch_log.find(r=>r.index===i).git===p.text.git_blob,label+".acquired-exact-text-git");
    const textRecord=authText(w,p.text,label+".complete-json-body");totalText+=textRecord.bytes;
    U.parseLosslessJSON(w.body);
    const q=JSON.parse(w.body);
    need(Object.keys(q).sort().join(",")==="count,index,offset,payload_base64,raw_bytes,raw_sha256,schema",label+".exact-part-fields");
    need(q.schema==="p196-exact38-selected-carrier-base64-part-v1"&&q.index===i&&q.count===23&&q.offset===offset&&q.raw_bytes===p.raw.bytes,label+".part-envelope");
    need(typeof q.payload_base64==="string"&&q.payload_base64.length===4*Math.ceil(p.raw.bytes/3),label+".bounded-base64-length");
    const raw=U.decodeCanonicalBase64(q.payload_base64);
    need(U.encodeCanonicalBase64(raw)===q.payload_base64,label+".canonical-base64-roundtrip");
    const rawRecord=U.rawIdentity(raw);
    need(equal(rawRecord,norm(p.raw)),label+".raw-byte-git-sha256");
    need(rawRecord.sha256===q.raw_sha256&&rawRecord.bytes===q.raw_bytes,label+".raw-envelope-identity");
    const prior=m.readbacks.find(r=>r.index===i);
    need(prior.literal_readback===true&&equal(norm(prior.text),textRecord)&&equal(norm(prior.raw),rawRecord),label+".upstream-readback-joins");
    whole.set(raw,offset);offset+=raw.length;
    records.push({index:i,file:p.file,offset:p.offset,text_record:textRecord,raw_record:rawRecord,canonical_base64:true,raw_bytes_received:true,complete_json_body_readback:true,recipient_text_acquisition_attempts:1});
  }
  need(offset===11815226&&offset===whole.length,"complete.contiguous-length-no-gap");
  const actual=U.rawIdentity(whole);
  need(equal(actual,norm(m.source))&&equal(actual,norm(upstream.complete_zip)),"complete.binary-byte-git-sha256");
  need(I.decoder.body.includes("(ROOT/'MANIFEST_FINAL.json')")&&I.decoder.body.includes("f'EXACT38_PART_{i:03}.json'")&&I.decoder.body.includes("base64.b64decode(encoded,validate=True)")&&I.decoder.body.includes("with zipfile.ZipFile(io.BytesIO(raw)) as z:"),"preserved-upstream-decoder-leaf-and-validation-contract");
  const result={
    schema:"p196-root179-a0-exact38-recipient-byte-custody-v1",
    status:"PASS_EXACT23_TEXT_AND_RAW_PARTS_COMPLETE_SELECTED_ZIP_BYTES_AUTHENTICATED",
    manifest_record:mr,unchanged_python_decoder_record:dr,upstream_reassembly_receipt_record:ur,
    complete_zip:actual,expected_filename:m.source.name,part_count:23,total_text_part_bytes:totalText,
    raw_chunk_size:524288,last_raw_part_bytes:280890,parts:records,all_offsets_contiguous:true,
    all_raw_parts_canonical_base64:true,complete_zip_reassembled_in_memory:true,binary_decoded_as_utf8:false,
    recipient_validation:{complete_text_git_bodies:23,complete_raw_part_identities:23,complete_zip_byte_length_sha256_git:true,zip_archive_opened:false,zip_crc_tested:false,zip_member_bytes_revalidated:false,zip_members_observed:null,inventory_records_observed:null,source_modules_observed:null,local_zip_file_created:false},
    upstream_zip_validation:{status:"REPORTED_BY_AUTHENTICATED_UPSTREAM_RECEIPT_NOT_REEXECUTED_BY_RECIPIENT",record:ur,zip_members:upstream.zip_members,inventory_records:upstream.inventory_records,source_modules:upstream.source_modules,payload_bytes:upstream.payload_bytes,metadata_records:upstream.metadata_records,decoder_contains_zip_crc_and_inventory_hash_checks:true},
    recipient_operations:{part_text_git_acquisitions:23,part_acquisition_attempts:23,raw_part_git_fetches:0,complete_binary_git_fetches:0,original333MB_reacquisitions:0,python_invocations:0,materializer_invocations:0,native_calls:0,old_source_gate_invocations:0,runtime_equivalence_claims:0,ref_mutations:0},
    qualification:"Recipient authenticated actual complete Git text bodies, canonical decoded raw parts and the exact complete binary selected-ZIP identity. The Python decoder and upstream ZIP CRC/member inventory validation were not executed locally. No runtime compatibility, materialized context, current Foundation copy, native acceptance or mathematical credit follows from this DATA custody receipt.",
    checks,check_count:checks.length
  };
  return result;
}