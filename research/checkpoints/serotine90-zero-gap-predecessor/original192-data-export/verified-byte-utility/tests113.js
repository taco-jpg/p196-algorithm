/* Fixed byte-integrity and lossless-JSON tests only. Call testRaw192ByteUtility(P196RawDataBytes,input). */
function testRaw192ByteUtility(U,I){
 const checks=[],check=(id,p,detail)=>{checks.push({id,pass:!!p,detail});if(!p)throw new Error("FAILED "+id);};
 const throws=f=>{try{f();return false;}catch(e){return e instanceof Error;}};
 const hex=a=>Array.from(a,b=>b.toString(16).padStart(2,"0")).join("");
 const unhex=s=>new Uint8Array((s.match(/../g)||[]).map(x=>parseInt(x,16)));
 for(const v of I.hash_vectors){
  const raw=U.asciiBytes(v.ascii!==undefined?v.ascii:v.repeat_ascii.repeat(v.repeat_count));
  if(v.sha1)check("sha1_"+v.name,U.sha1Bytes(raw)===v.sha1,{bytes:raw.length,expected:v.sha1});
  if(v.sha256)check("sha256_"+v.name,U.sha256Bytes(raw)===v.sha256,{bytes:raw.length,expected:v.sha256});
  if(v.git_blob)check("git_"+v.name,U.gitBlobSha1(raw)===v.git_blob,{bytes:raw.length,expected:v.git_blob});
 }
 for(let i=0;i<I.base64_vectors.length;i++){const [plain,encoded]=I.base64_vectors[i],raw=U.asciiBytes(plain);check("RFC4648_"+i,U.encodeCanonicalBase64(raw)===encoded&&U.equalBytes(U.decodeCanonicalBase64(encoded),raw),encoded);}
 check("binary_base64_no_UTF8_reinterpretation",hex(U.decodeCanonicalBase64("AP+A"))==="00ff80"&&U.encodeCanonicalBase64(unhex("00ff80"))==="AP+A","00ff80");
 for(let i=0;i<I.malformed_base64.length;i++)check("bad_base64_"+i,throws(()=>U.decodeCanonicalBase64(I.malformed_base64[i])),I.malformed_base64[i]);
 for(let i=0;i<I.utf8_vectors.length;i++){const v=I.utf8_vectors[i];check("UTF8_"+i,hex(U.utf8Encode(v.text))===v.hex&&U.utf8Decode(unhex(v.hex))===v.text,v.hex);}
 for(let i=0;i<I.malformed_utf8.length;i++)check("bad_UTF8_"+i,throws(()=>U.utf8Decode(unhex(I.malformed_utf8[i]))),I.malformed_utf8[i]);
 check("unpaired_high_surrogate",throws(()=>U.utf8Encode("\ud800")),"reject");
 check("unpaired_low_surrogate",throws(()=>U.utf8Encode("\udc00")),"reject");
 check("ASCII_nonASCII_rejected",throws(()=>U.asciiBytes("\u00e9")),"reject");
 const doc=U.parseLosslessJSON(I.synthetic_ns_json),v=doc.value;
 check("source_text_exact",doc.source_text===I.synthetic_ns_json,doc.statistics);
 check("safe_integer_number",v.safe===9007199254740991&&typeof v.safe==="number","MAX_SAFE_INTEGER");
 check("unsafe_integer_exact_tag",v.unsafe[U.NUMBER_TAG]==="unsafe-integer"&&v.unsafe.source==="9007199254740993"&&v.negative.source==="-9007199254740993",v.unsafe);
 check("unsafe_ns_exact_tag",v.snapshot.f.mtime_ns.source==="1783941836579141836"&&v.snapshot.f.ctime_ns.source==="1783941836579141837",v.snapshot.f);
 check("native_rounding_negative_control",JSON.parse("1783941836579141836")===JSON.parse("1783941836579141837"),"This synthetic adjacent pair collapses under ordinary Number parsing.");
 check("exact_ns_difference_preserved",!U.equalLosslessValues(v.snapshot.f.mtime_ns,v.snapshot.f.ctime_ns),"adjacent integers remain distinct");
 check("snapshot_equality_ignores_key_order",U.equalLosslessValues(v.snapshot,v.final),"exact tagged decimal equality");
 check("untrusted_unsafe_Numbers_rejected",throws(()=>U.equalLosslessValues(JSON.parse("1783941836579141836"),JSON.parse("1783941836579141837"))),"requires lossless tags");
 check("noninteger_lexemes_preserved",v.lexical.map(x=>x.source).join("|")==="-0|1.0|1e+3|1e400"&&v.lexical[0][U.NUMBER_TAG]==="negative-zero"&&v.lexical[3][U.NUMBER_TAG]==="decimal-or-exponent",v.lexical);
 check("quoted_decimal_stays_string",v.quoted==="9007199254740993"&&typeof v.quoted==="string","not a numeric token");
 check("tagged_values_JSON_serializable",U.equalLosslessValues(v,JSON.parse(JSON.stringify(v))),"no BigInt, Infinity or unsafe numeric values returned");
 const paths=doc.number_tokens.filter(x=>x.kind==="unsafe-integer").map(x=>[x.path,x.source]);
 check("number_paths_retained",paths.some(x=>JSON.stringify(x[0])==='["snapshot","f","mtime_ns"]'&&x[1]==="1783941836579141836"),paths);
 const order=U.parseLosslessJSON('{"2":9007199254740993,"1":9007199254740995}');
 check("integer_property_reviver_order_independent",order.value["2"].source==="9007199254740993"&&order.value["1"].source==="9007199254740995"&&order.number_tokens[0].path[0]==="2","source-path correspondence survives native integer-key reordering");
 check("root_unsafe_number",U.parseLosslessJSON("9007199254740993").value.source==="9007199254740993","root key is handled");
 check("escaped_reserved_key_rejected",throws(()=>U.parseLosslessJSON('{"\\u0024p196_json_number":"unsafe-integer"}')),"decoded key checked");
 check("escaped_surrogate_in_JSON_preserved",U.parseLosslessJSON('"\\ud800"').value.charCodeAt(0)===0xd800,"escaped JSON string data remains exact");
 check("literal_unpaired_surrogate_JSON_rejected",throws(()=>U.parseLosslessJSON('"'+String.fromCharCode(0xd800)+'"')),"not valid UTF-8 source text");
 for(let i=0;i<I.malformed_json.length;i++)check("bad_JSON_"+i,throws(()=>U.parseLosslessJSON(I.malformed_json[i])),I.malformed_json[i]);
 check("JSON_depth_bound",throws(()=>U.parseLosslessJSON("[".repeat(130)+"0"+"]".repeat(130))),"reject before native recursive reviver");
 check("JSON_number_length_bound",throws(()=>U.parseLosslessJSON("1".repeat(10001))),"10000-digit cap");
 check("raw_encoder_bound",throws(()=>U.encodeCanonicalBase64(new Uint8Array(U.LIMITS.raw_bytes+1))),"8MiB raw cap");
 check("base64_input_bound",throws(()=>U.decodeCanonicalBase64("A".repeat(4*Math.ceil(U.LIMITS.raw_bytes/3)+4))),"reject before decode allocation");
 check("frozen_limits",Object.isFrozen(U.LIMITS)&&Object.isFrozen(U),"immutable API constants");
 const makeFile=(text,offsets,path)=>{
  const raw=U.utf8Encode(text),chunks=[],transports=[];
  for(let i=0;i+1<offsets.length;i++){const part=raw.subarray(offsets[i],offsets[i+1]),encoded=U.encodeCanonicalBase64(part),ri=U.rawIdentity(part),ai=U.asciiIdentity(encoded);
   chunks.push({...ri,raw_offset:offsets[i],transport_bytes:ai.bytes,transport_encoding:"base64_text",transport_git_blob:ai.computed_git_blob,transport_sha256:ai.sha256});transports.push(encoded);}
  return {record:{path,...U.rawIdentity(raw),chunks},transports,raw};
 };
 const len=U.utf8Encode(I.synthetic_ns_json).length,fixture=makeFile(I.synthetic_ns_json,[0,17,90,len],"fixture/synthetic-ns.json");
 const assembled=U.assembleVerifiedFile(fixture.record,fixture.transports);
 check("contiguous_chunk_assembly",U.equalBytes(assembled.raw_bytes,fixture.raw)&&assembled.chunks.length===3,assembled.raw_identity);
 const analyzed=U.analyzeVerifiedJSONFile(fixture.record,fixture.transports);
 check("verified_JSON_complete_chain",analyzed.utf8_roundtrip&&U.equalLosslessValues(analyzed.json.value,doc.value)&&analyzed.raw_identity.sha256===fixture.record.sha256,analyzed.raw_identity);
 const unicode=makeFile("A\u20ac\ud83d\ude00",[0,2,5,8],"fixture/split-utf8.txt");
 check("chunks_may_split_UTF8_sequences",U.verifyUtf8RoundTrip(U.assembleVerifiedFile(unicode.record,unicode.transports).raw_bytes).text==="A\u20ac\ud83d\ude00","decode only after full byte assembly");
 const copy=x=>JSON.parse(JSON.stringify(x));
 for(const kind of ["gap","overlap","reorder","missing","length","encoding","transportSHA","rawSHA","fileSHA"]){
  const record=copy(fixture.record),transports=fixture.transports.slice();
  if(kind==="gap")record.chunks[1].raw_offset++;
  if(kind==="overlap")record.chunks[1].raw_offset--;
  if(kind==="reorder")record.chunks.reverse();
  if(kind==="missing")transports.pop();
  if(kind==="length")record.bytes++;
  if(kind==="encoding")record.chunks[0].transport_encoding="base64url";
  if(kind==="transportSHA")record.chunks[0].transport_sha256="0".repeat(64);
  if(kind==="rawSHA")record.chunks[0].sha256="0".repeat(64);
  if(kind==="fileSHA")record.sha256="0".repeat(64);
  check("bad_chunk_"+kind,throws(()=>U.assembleVerifiedFile(record,transports)),"reject");
 }
 const raw=U.asciiBytes("foo"),encoded="Zm9v",ri=U.rawIdentity(raw),ai=U.asciiIdentity(encoded);
 check("separate_ASCII_and_raw_identities",ri.bytes===3&&ai.bytes===4&&ri.sha256!==ai.sha256&&U.equalBytes(U.verifyBase64Transport(encoded,ai,ri).raw_bytes,raw),{ASCII:ai,raw:ri});
 for(const field of ["bytes","computed_git_blob","sha256"]){
  const bad={...ai};bad[field]=field==="bytes"?5:field==="computed_git_blob"?"0".repeat(40):"0".repeat(64);
  check("bad_ASCII_identity_"+field,throws(()=>U.verifyBase64Transport(encoded,bad,ri)),"reject");
 }
 const asciiText='{"metadata":"synthetic"}\n',ascii=U.asciiIdentity(asciiText);
 check("exact_ASCII_record_identity",U.verifyASCIIRecord(asciiText,ascii).text===asciiText,ascii);
 check("ASCII_newline_identity_sensitive",throws(()=>U.verifyASCIIRecord(asciiText.slice(0,-1),ascii)),"no trimming");
 const empty={path:"fixture/empty",...U.rawIdentity(new Uint8Array()),chunks:[]};
 check("empty_file_canonical",U.assembleVerifiedFile(empty,[]).raw_bytes.length===0,empty);
 check("original_envelope_mapping_only",Object.keys(I.parent_envelope_shape_only).every(k=>Object.keys(fixture.record.chunks[0]).includes(k)),I.parent_envelope_status);
 return {schema:"p196-raw192-byte-utility-author-tests-v1",status:"PASS",checks:checks.length,results:checks,
   synthetic_transport_fixture:{record:fixture.record,transport_texts:fixture.transports},
   lossless_schema_example:doc.value.snapshot.f,scope:I.scope,
   original192_payload_acquired:false,mathematical_acceptance:false};
}
