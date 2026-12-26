/* Extension tests: bounded synthetic logical records plus supplied export metadata only. */
function testRaw192LogicalRecords(U,input) {
  "use strict";
  const results=[];
  function ok(id,condition,detail){if(!condition)throw new Error("logical test failed: "+id);results.push({id,pass:true,detail});}
  function rejects(id,run){let message;try{run();}catch(e){message=String(e.message);}ok(id,typeof message==="string",message);}
  const clone=x=>JSON.parse(JSON.stringify(x));
  function fixture(text,cuts,label) {
    const raw=U.utf8Encode(text,U.LIMITS.logical_record_bytes),points=[0,...cuts,raw.length],parts=[],physical=[];
    for(let i=0;i+1<points.length;i++){
      const bytes=raw.slice(points[i],points[i+1]),path=label+"/part-"+i,identity=U.rawIdentity(bytes);
      parts.push({path,offset:points[i],...identity});physical.push({path,raw_bytes:bytes});
    }
    return {raw,member:{original_member:label,...U.rawIdentity(raw),parts},physical};
  }
  const text=input.logical_fixture,encoded=U.utf8Encode(text);
  const euro=encoded.findIndex((v,i)=>v===0xe2&&encoded[i+1]===0x82&&encoded[i+2]===0xac);
  const f=fixture(text,[euro+1,euro+2],"synthetic/original.json");
  ok("fixture_splits_UTF8_and_JSON",euro>0&&f.physical.length===3,{bytes:f.raw.length,cuts:f.member.parts.map(p=>p.offset)});
  rejects("first_fragment_is_not_complete_JSON",()=>U.parseLosslessJSON(U.utf8Decode(f.physical[0].raw_bytes)));
  const assembled=U.assembleVerifiedRecord(f.member,f.physical);
  ok("logical_three_part_identity",U.equalBytes(assembled.raw_bytes,f.raw)&&assembled.physical_parts.length===3,assembled.raw_identity);
  const analyzed=U.analyzeVerifiedJSONRecord(f.member,f.physical),direct=U.parseLosslessJSON(text);
  ok("whole_record_lossless_matches_direct",U.equalLosslessValues(analyzed.json.value,direct.value)&&analyzed.json.source_text===text,{schema:analyzed.schema,statistics:analyzed.json.statistics});
  ok("whole_record_ns_lexemes",analyzed.json.value.mtime_ns.source==="1783941836579141836"&&analyzed.json.value.ctime_ns.source==="1783941836579141837",analyzed.json.value.mtime_ns);
  const transported=f.physical.map((p,i)=>{
    const ascii=U.encodeCanonicalBase64(p.raw_bytes),asciiID=U.asciiIdentity(ascii),rawID=U.rawIdentity(p.raw_bytes);
    const file={path:p.path,...rawID,chunks:[{raw_offset:0,...rawID,transport_bytes:asciiID.bytes,transport_encoding:"base64_text",transport_git_blob:asciiID.computed_git_blob,transport_sha256:asciiID.sha256}]};
    return U.assembleVerifiedFile(file,[ascii]);
  });
  const integrated=U.analyzeVerifiedJSONRecord(f.member,transported);
  ok("base64_to_physical_to_logical_chain",U.equalLosslessValues(integrated.json.value,direct.value),integrated.raw_identity);
  for(const [name,mutate] of [
    ["gap",m=>m.parts[1].offset++],
    ["overlap",m=>m.parts[1].offset--],
    ["offset_type",m=>m.parts[1].offset=String(m.parts[1].offset)],
    ["metadata_reorder",m=>m.parts.reverse()],
    ["duplicate_path",m=>m.parts[1].path=m.parts[0].path],
    ["part_byte_count",m=>m.parts[1].bytes++],
    ["part_SHA256",m=>m.parts[1].sha256="0".repeat(64)],
    ["part_Git",m=>m.parts[1].computed_git_blob="0".repeat(40)],
    ["whole_byte_count",m=>m.bytes++],
    ["whole_SHA256",m=>m.sha256="0".repeat(64)],
    ["whole_Git",m=>m.computed_git_blob="0".repeat(40)],
    ["missing_full_Git",m=>delete m.computed_git_blob],
    ["missing_full_SHA256",m=>delete m.sha256],
    ["missing_original_name",m=>delete m.original_member],
    ["physical_bound",m=>m.parts[0].bytes=U.LIMITS.raw_bytes+1],
    ["logical_bound",m=>m.bytes=U.LIMITS.logical_record_bytes+1]
  ]){const m=clone(f.member);mutate(m);rejects("reject_"+name,()=>U.assembleVerifiedRecord(m,f.physical));}
  rejects("reject_missing_physical_part",()=>U.assembleVerifiedRecord(f.member,f.physical.slice(0,2)));
  rejects("reject_extra_physical_part",()=>U.assembleVerifiedRecord(f.member,f.physical.concat(f.physical[0])));
  rejects("reject_physical_reorder",()=>U.assembleVerifiedRecord(f.member,f.physical.slice().reverse()));
  rejects("reject_physical_path_mismatch",()=>U.assembleVerifiedRecord(f.member,[{...f.physical[0],path:"wrong"},...f.physical.slice(1)]));
  const changed=f.physical.map(p=>({path:p.path,raw_bytes:p.raw_bytes.slice()}));changed[0].raw_bytes[0]^=1;
  rejects("reject_mutated_part_bytes",()=>U.assembleVerifiedRecord(f.member,changed));
  const empty={original_member:"empty",...U.rawIdentity(new Uint8Array(0)),parts:[]};
  ok("canonical_empty_record",U.assembleVerifiedRecord(empty,[]).raw_bytes.length===0,empty);
  rejects("empty_is_not_JSON",()=>U.analyzeVerifiedJSONRecord(empty,[]));
  ok("bounds_separate_and_explicit",U.LIMITS.raw_bytes===8388608&&U.LIMITS.ascii_code_units===16777216&&U.LIMITS.logical_record_bytes===33554432&&U.LIMITS.json_code_units===33554432,{physical:U.LIMITS.raw_bytes,logical:U.LIMITS.logical_record_bytes});
  const metadataText=input.export_metadata_text,metadataRaw=U.utf8Encode(metadataText);
  U.assertIdentity(U.rawIdentity(metadataRaw),input.export_metadata_identity,"supplied export metadata");
  const metadata=U.parseLosslessJSON(metadataText).value;
  let partCount=0,maxBytes=0;const rows=[];
  for(const member of metadata.selected_members){
    let offset=0;const paths=new Set();
    for(const part of member.parts){
      ok("mapping_"+part.path,part.offset===offset&&part.bytes>0&&part.bytes<=U.LIMITS.raw_bytes&&!paths.has(part.path),{offset:part.offset,bytes:part.bytes});
      paths.add(part.path);offset+=part.bytes;partCount++;
    }
    ok("member_length_"+member.original_member,offset===member.bytes&&member.bytes<=U.LIMITS.logical_record_bytes,{bytes:member.bytes,parts:member.parts.length});
    maxBytes=Math.max(maxBytes,member.bytes);rows.push({original_member:member.original_member,bytes:member.bytes,physical_parts:member.parts.length});
  }
  ok("metadata_ten_originals_fifteen_parts",metadata.selected_members.length===10&&partCount===15,{originals:metadata.selected_members.length,physical_parts:partCount});
  ok("metadata_largest_requires_extension",maxBytes===17777045&&maxBytes>16777216&&maxBytes<U.LIMITS.logical_record_bytes,maxBytes);
  const largePrefix='{"padding":"',largeSuffix='","mtime_ns":1783941836579141836,"ctime_ns":1783941836579141837}';
  const largeText=largePrefix+"a".repeat(input.large_fixture_bytes-largePrefix.length-largeSuffix.length)+largeSuffix;
  const large=fixture(largeText,[8388608,16777216],"synthetic/same-largest-size.json");
  const largeAnalysis=U.analyzeVerifiedJSONRecord(large.member,large.physical);
  ok("largest_size_whole_record_hash_and_parse",large.raw.length===17777045&&largeAnalysis.json.source_text===largeText,largeAnalysis.raw_identity);
  ok("largest_size_three_exact_physical_lengths",JSON.stringify(large.member.parts.map(p=>p.bytes))===JSON.stringify([8388608,8388608,999829]),large.member.parts.map(p=>p.bytes));
  ok("largest_size_unsafe_ns_retained",largeAnalysis.json.value.mtime_ns.source==="1783941836579141836"&&largeAnalysis.json.value.ctime_ns.source==="1783941836579141837",largeAnalysis.json.statistics);
  ok("largest_size_roundtrip",U.equalBytes(U.utf8Encode(largeAnalysis.json.source_text,U.LIMITS.logical_record_bytes),large.raw),{bytes:large.raw.length});
  rejects("large_record_not_a_single_physical_file",()=>U.assembleVerifiedFile({path:"wrong-physical-size",...large.member,chunks:[]},[]));
  return {schema:"p196-raw192-logical-record-extension-tests-v1",status:"PASS",checks:results.length,results,
    source_payload_scope:"Only supplied 14820-byte metadata and synthetic JSON; no original payload part acquired.",
    selected_mapping:rows,large_synthetic_recipe:{bytes:input.large_fixture_bytes,prefix:largePrefix,padding:"ASCII a",suffix:largeSuffix,part_lengths:[8388608,8388608,999829]},
    large_synthetic_identity:largeAnalysis.raw_identity,original_payload_acquired:false,mathematical_acceptance:false};
}
