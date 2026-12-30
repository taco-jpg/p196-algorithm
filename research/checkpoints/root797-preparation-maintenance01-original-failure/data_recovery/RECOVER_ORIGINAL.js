function recoverOriginalMaintenanceData(originalMetaPart, gzipCodecSource, reviewedBase64Source) {
 const C=(new Function(gzipCodecSource))();
 const decodeBase64=(0,eval)(reviewedBase64Source+"\ndecodeBase64");
 const must=(x,m)=>{if(!x)throw Error(m);};
 const originalBytes=C.bytesOf(originalMetaPart);
 must(originalBytes.length===40667&&C.sha256Bytes(originalBytes)==="217e95e13e5dd7a282226e4f83ef3396e4aada73f6ea6a87e001bb0888989c89"&&C.gitBlob(originalBytes)==="26f9068f8a3f40e2daf4d1e26bc61dcee35d3492","Original stream identity");
 const records=originalMetaPart.trimEnd().split("\n").map(line=>{
   const m=/^\S+ P196_MAIN_MAINTENANCE_EXPORT_(META|PART) (\{.*\})$/.exec(line);
   must(!!m,"Unexpected stream line");return{kind:m[1],value:JSON.parse(m[2])};
 });
 must(records.length===2&&records[0].kind==="META"&&records[1].kind==="PART","Exact one META/one PART inventory");
 const meta=records[0].value,part=records[1].value;
 must(meta.schema==="p196-main-maintenance-export-v1"&&meta.parts===1&&meta.complete_bundle_in_stdout===true&&meta.export_status==="COMPLETE_STDOUT_BUNDLE","META completeness");
 must(meta.candidate==="db9b1cee88d24250c6ebe69032b199fc2f9cd119"&&meta.input_tree==="830a434cf017fce81cf75be1e50d81c0fa4ef986","Fixed candidate/tree");
 must(part.order===1&&part.of===1&&part.offset===0&&part.base64.length===39068,"PART boundaries");
 must(meta.compressed.bytes===29301&&meta.uncompressed.bytes===157372&&part.bundle_sha256===meta.compressed.sha256,"Fixed bounded lengths");
 const compressed=decodeBase64(part.base64);
 const pin=b=>({bytes:b.length,sha256:C.sha256Bytes(b),git_blob_sha1:C.gitBlob(b)});
 const cp=pin(compressed),expectedCompressed={bytes:29301,sha256:"25f9892ee493f0c06cfad4981a31185fa43774c73fdca6337e6d1d255ed47a80",git_blob_sha1:"140c93f1b157b67a1952cde914c6fdf56ab7534b"};
 for(const key of Object.keys(expectedCompressed))must(cp[key]===expectedCompressed[key]&&meta.compressed[key]===expectedCompressed[key]&&part.decoded[key]===expectedCompressed[key],"Compressed/PART/META "+key);
 const raw=C.gunzipBounded(compressed,157372,157372),rp=pin(raw),expectedRaw={bytes:157372,sha256:"9bccb2018f6d9b0b893fad2d3a3a46b7a3e29ee6b070a96a31894a62a31f4789",git_blob_sha1:"56f3832645ecabac0ad295cfbee4b6120e414e87"};
 for(const key of Object.keys(expectedRaw))must(rp[key]===expectedRaw[key]&&meta.uncompressed[key]===expectedRaw[key],"Uncompressed/META "+key);
 const text=C.utf8Decode(raw);
 must(C.bytesOf(text).length===157372&&C.sha256Bytes(C.bytesOf(text))===rp.sha256,"Strict UTF8 roundtrip");
 return {meta,compressed_pin:cp,uncompressed_pin:rp,text,parsed_for_navigation_only:JSON.parse(text),gzip_crc_size_stream_end_checked:true,original_raw_text_unchanged:true};
}

