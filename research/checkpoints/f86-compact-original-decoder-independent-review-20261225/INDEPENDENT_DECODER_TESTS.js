"use strict";
function makeIndependentCodecFixtures() {
 function crc(a){let c=0xffffffff;for(const b of a){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return(c^0xffffffff)>>>0;}
 const u32=n=>[n&255,(n>>>8)&255,(n>>>16)&255,(n>>>24)&255];
 class Bits {
  constructor(){this.a=[];this.bit=0;}
  put(v,n){for(let i=0;i<n;i++){const at=this.bit++;this.a[at>>>3]=(this.a[at>>>3]||0)|(((v>>>i)&1)<<(at&7));}}
  huff(v,n){for(let i=n-1;i>=0;i--)this.put((v>>>i)&1,1);}
  align(){while(this.bit&7)this.put(0,1);}
  bytes(){return Uint8Array.from(this.a);}
 }
 function fixed(w,s){if(s<=143)w.huff(48+s,8);else if(s<=255)w.huff(400+s-144,9);else if(s<=279)w.huff(s-256,7);else w.huff(192+s-280,8);}
 function fixedBlock(w,literals,last=true){w.put(last?1:0,1);w.put(1,2);for(const x of literals)fixed(w,x);fixed(w,256);}
 function storedBlock(w,raw,last=true){w.put(last?1:0,1);w.put(0,2);w.align();w.put(raw.length,16);w.put(raw.length^65535,16);for(const b of raw)w.put(b,8);}
 function wrap(raw,def){return Uint8Array.from([31,139,8,0,0,0,0,0,0,3,...def,...u32(crc(raw)),...u32(raw.length)]);}
 function codes(lengths){const out=new Map();let code=0,last=0;for(const [length,symbol]of lengths.map((n,i)=>[n,i]).filter(x=>x[0]>0).sort((a,b)=>a[0]-b[0]||a[1]-b[1])){code*=2**(length-last);out.set(symbol,{code,length});code++;last=length;}return out;}
 const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
 function dynamicHeader(w,ll,dd,seq,cl){const c=codes(cl);w.put(1,1);w.put(2,2);w.put(ll.length-257,5);w.put(dd.length-1,5);let n=19;while(n>4&&!cl[order[n-1]])n--;w.put(n-4,4);for(let i=0;i<n;i++)w.put(cl[order[i]],3);for(const token of seq){const sym=typeof token==="number"?token:token.sym,code=c.get(sym);w.huff(code.code,code.length);if(typeof token==="object")w.put(token.extra,token.bits);}}
 const valid=[],invalid=[],observation=[];
 const add=(name,raw,w,extra={})=>valid.push({name,raw:Uint8Array.from(raw),gzip:wrap(raw,w.bytes()),...extra});
 let w=new Bits();fixedBlock(w,[65]);add("fixed_A_reference",[65],w);
 w=new Bits();const octets=Uint8Array.from({length:256},(_,i)=>i);fixedBlock(w,octets);add("fixed_all_256_literals",octets,w);
 w=new Bits();w.put(1,1);w.put(1,2);fixed(w,65);fixed(w,285);w.huff(0,5);fixed(w,256);add("overlap_distance1_length258",new Uint8Array(259).fill(65),w);
 w=new Bits();w.put(1,1);w.put(1,2);fixed(w,88);fixed(w,89);fixed(w,285);w.huff(1,5);fixed(w,256);add("overlap_distance2_length258",Uint8Array.from({length:260},(_,i)=>i%2?89:88),w);
 const prefix=Uint8Array.from({length:32768},(_,i)=>(i*17+3)&255);
 w=new Bits();storedBlock(w,prefix,false);w.put(1,1);w.put(1,2);fixed(w,285);w.huff(29,5);w.put(8191,13);fixed(w,256);add("cross_block_distance32768_length258",Uint8Array.from([...prefix,...prefix.slice(0,258)]),w);
 w=new Bits();fixedBlock(w,[65],false);storedBlock(w,[66,67,68],true);add("unaligned_fixed_to_stored",[65,66,67,68],w);
 w=new Bits();storedBlock(w,[],false);fixedBlock(w,[49,50,51],true);add("empty_stored_then_fixed",[49,50,51],w);
 const ll=Array(257).fill(0);ll[65]=1;ll[66]=2;ll[256]=2;
 const dd=[0],cl=Array(19).fill(0);cl[0]=1;cl[1]=2;cl[2]=2;
 w=new Bits();dynamicHeader(w,ll,dd,[...ll,...dd],cl);const lc=codes(ll);for(const x of [65,66,65,256]){const z=lc.get(x);w.huff(z.code,z.length);}add("dynamic_no_distance_literals",[65,66,65],w);
 const clRun=Array(19).fill(0);clRun[0]=3;clRun[1]=2;clRun[2]=2;clRun[16]=3;clRun[17]=3;clRun[18]=3;
 const seq=[0,{sym:16,extra:3,bits:2},{sym:17,extra:0,bits:3},{sym:18,extra:44,bits:7},1,2,{sym:18,extra:127,bits:7},{sym:18,extra:40,bits:7},2,0];
 w=new Bits();dynamicHeader(w,ll,dd,seq,clRun);for(const x of [66,65,256]){const z=lc.get(x);w.huff(z.code,z.length);}add("dynamic_all_three_repeat_codes",[66,65],w);
 const single=Array(257).fill(0);single[256]=1;const clSingle=Array(19).fill(0);clSingle[0]=1;clSingle[1]=1;
 w=new Bits();dynamicHeader(w,single,[0],[...single,0],clSingle);w.huff(0,1);add("dynamic_single_end_code",[],w);
 const bad=(name,w,raw=[])=>{const d=w.bytes();invalid.push({name,gzip:wrap(raw,d.length<2?Uint8Array.from([...d,0]):d),expectedBytes:raw.length});};
 w=new Bits();w.put(1,1);w.put(3,2);bad("reserved_block_type",w);
 for(const sym of [286,287]){w=new Bits();w.put(1,1);w.put(1,2);fixed(w,sym);fixed(w,256);bad("reserved_literal_"+sym,w);}
 for(const ds of [30,31]){w=new Bits();w.put(1,1);w.put(1,2);fixed(w,65);fixed(w,257);w.huff(ds,5);fixed(w,256);bad("reserved_distance_"+ds,w,[65]);}
 w=new Bits();w.put(1,1);w.put(1,2);fixed(w,257);w.huff(0,5);fixed(w,256);bad("backreference_before_output",w,[]);
 w=new Bits();w.put(1,1);w.put(1,2);fixed(w,65);fixed(w,285);w.huff(0,5);fixed(w,256);bad("backreference_output_overflow",w,[65]);
 w=new Bits();w.put(1,1);w.put(2,2);w.put(31,5);w.put(0,5);w.put(0,4);bad("dynamic_reserved_HLIT",w);
 w=new Bits();w.put(1,1);w.put(2,2);w.put(0,5);w.put(0,5);w.put(0,4);for(const n of [1,1,1,0])w.put(n,3);bad("dynamic_oversubscribed_code_length_tree",w);
 w=new Bits();const clRepeat=Array(19).fill(0);clRepeat[16]=1;clRepeat[18]=1;dynamicHeader(w,ll,dd,[{sym:16,extra:0,bits:2}],clRepeat);bad("repeat16_without_predecessor",w);
 w=new Bits();dynamicHeader(w,ll,dd,[{sym:18,extra:127,bits:7},{sym:18,extra:127,bits:7}],clRepeat);bad("code_length_repeat_overflow",w);
 const noEnd=Array(257).fill(0);noEnd[65]=1;noEnd[66]=1;w=new Bits();dynamicHeader(w,noEnd,[0],[...noEnd,0],clSingle);bad("missing_end_code",w);
 const over=Array(257).fill(0);over[65]=1;over[66]=1;over[256]=1;w=new Bits();dynamicHeader(w,over,[0],[...over,0],clSingle);bad("oversubscribed_literal_tree",w);
 const incomplete=Array(257).fill(0);incomplete[65]=2;incomplete[256]=2;w=new Bits();dynamicHeader(w,incomplete,[0],[...incomplete,0],cl);const ic=codes(incomplete);w.huff(ic.get(65).code,2);w.huff(ic.get(256).code,2);observation.push({name:"undersubscribed_literal_tree",gzip:wrap([65],w.bytes()),expectedBytes:1,raw:Uint8Array.of(65)});
 return {valid,invalid,observation,crc,wrap,storedBlock,fixedBlock,fixed,Bits};
}

"use strict";
function runIndependentDeflateCore(C,H,B) {
 const rows=[],observations=[];
 for(const f of B.valid){try{const d=C.gunzipCompactBounded(f.gzip,f.raw.length);rows.push({name:f.name,pass:d.bytes.length===f.raw.length&&d.bytes.every((x,i)=>x===f.raw[i]),blocks:d.blocks,raw_bytes:d.bytes.length,gzip_bytes:f.gzip.length,raw_sha256:H.sha256bytes(d.bytes),max_distance:d.max_distance,max_length:d.max_length});}catch(e){rows.push({name:f.name,pass:false,error:String(e)});}}
 for(const f of B.invalid){let error=null;try{C.gunzipCompactBounded(f.gzip,f.expectedBytes);}catch(e){error=String(e);}rows.push({name:f.name,pass:error!==null,rejection:error,gzip_bytes:f.gzip.length});}
 for(const f of B.observation){try{const d=C.gunzipCompactBounded(f.gzip,f.expectedBytes);observations.push({name:f.name,accepted:true,raw_exact:d.bytes.length===f.raw.length&&d.bytes.every((x,i)=>x===f.raw[i]),gzip_hex:Array.from(f.gzip,x=>x.toString(16).padStart(2,"0")).join(""),bytes:d.bytes.length});}catch(e){observations.push({name:f.name,accepted:false,error:String(e)});}}
 return {rows,observations};
}

"use strict";
function runIndependentCodecEdges(C,H,B) {
 const checks=[],same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const add=(name,pass,details={})=>checks.push({name,pass:!!pass,...details});
 const reject=(name,fn)=>{let e=null;try{fn();}catch(x){e=String(x);}add(name,e!==null,{rejection:e});};
 const hex=s=>Uint8Array.from(s.match(/../g)||[],x=>parseInt(x,16));
 function b64(a){const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let word=0,n=0,s="";for(const b of a){word=(word<<8)|b;n+=8;while(n>=6){n-=6;s+=alphabet[(word>>>n)&63];}}if(n)s+=alphabet[(word<<(6-n))&63];while(s.length%4)s+="=";return s;}
 add("crc_standard_123456789",C.compactCRC32(Uint8Array.from(H.utf8("123456789")))===0xcbf43926&&B.crc(Uint8Array.from(H.utf8("123456789")))===0xcbf43926);
 add("hash_helper_SHA256_empty",H.sha256bytes([])==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 add("hash_helper_SHA256_abc",H.sha256bytes(H.utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 add("hash_helper_SHA1_abc",H.sha1bytes(H.utf8("abc"))==="a9993e364706816aba3e25717850c26c9cd0d89d");
 for(let n=0;n<=65;n++){const a=Uint8Array.from({length:n},(_,i)=>(i*73+n)&255),s=b64(a);add("base64_independent_length_"+n,C.compactBase64Encode(a)===s&&same(C.compactBase64Decode(s,n),a));}
 for(const [name,s,n] of [["non_quartet","A",8],["invalid_character","AA!A",8],["leading_padding","=AAA",8],["second_padding","A=AA",8],["middle_padding","AA=A",8],["premature_padding","AA==AAAA",8],["extra_padding","====",8],["trailing_space","AA== ",8],["embedded_CRLF","AA\r\n==",8],["nonzero_two_padding_bits","AB==",8],["nonzero_one_padding_bits","AAB=",8],["decoded_bound","AAAA",2]])reject("base64_reject_"+name,()=>C.compactBase64Decode(s,n));
 const scalars=[[0,"00"],[0x7f,"7f"],[0x80,"c280"],[0x7ff,"dfbf"],[0x800,"e0a080"],[0xd7ff,"ed9fbf"],[0xe000,"ee8080"],[0xffff,"efbfbf"],[0x10000,"f0908080"],[0x10ffff,"f48fbfbf"]];
 for(const [cp,h]of scalars)add("UTF8_boundary_"+cp.toString(16),C.compactUTF8(hex(h))===String.fromCodePoint(cp));
 for(const [name,h]of [["continuation_lead","80"],["overlong_two","c080"],["overlong_three","e08080"],["overlong_four","f0808080"],["surrogate_first","eda080"],["surrogate_last","edbfbf"],["above_max","f4908080"],["invalid_lead","f5808080"],["invalid_continuation","e08041"],["truncated_two","c2"],["truncated_three","e0a0"],["truncated_four","f09080"]])reject("UTF8_reject_"+name,()=>C.compactUTF8(hex(h)));

 const z=B.valid.find(r=>r.name==="fixed_A_reference").gzip;
 for(const [name,index,value]of [["bad_magic",0,0],["bad_method",2,0],["optional_text_flag",3,1],["optional_FHCRC_flag",3,2],["optional_extra_flag",3,4],["optional_filename_flag",3,8],["optional_comment_flag",3,16],["reserved_flag",3,128]]){const a=z.slice();a[index]=value;reject("gzip_profile_reject_"+name,()=>C.gunzipCompactBounded(a,1));}
 reject("gzip_reject_concatenated_members",()=>C.gunzipCompactBounded(Uint8Array.from([...z,...z]),1));
 reject("gzip_reject_negative_raw",()=>C.gunzipCompactBounded(z,-1));
 reject("gzip_reject_fractional_raw",()=>C.gunzipCompactBounded(z,0.5));
 reject("gzip_reject_raw_not_number",()=>C.gunzipCompactBounded(z,"1"));
 let w=new B.Bits();B.fixedBlock(w,[65],true);reject("gzip_reject_literal_output_overflow",()=>C.gunzipCompactBounded(B.wrap([],w.bytes()),0));
 reject("gzip_reject_bitstream_truncation",()=>C.gunzipCompactBounded(B.wrap([65],z.slice(10,11)),1));
 const badLEN=new B.Bits();B.storedBlock(badLEN,[65],true);const badgz=B.wrap([65],badLEN.bytes());badgz[13]^=1;reject("gzip_reject_LEN_NLEN",()=>C.gunzipCompactBounded(badgz,1));
 const padded=z.slice();padded[12]|=128;add("gzip_unused_final_alignment_bits_ignored",same(C.gunzipCompactBounded(padded,1).bytes,Uint8Array.of(65)));
 const fields=z.slice();fields[4]=123;fields[8]=255;fields[9]=255;add("gzip_nonsemantic_header_fields_ignored",same(C.gunzipCompactBounded(fields,1).bytes,Uint8Array.of(65)));
 const paths=Array.from({length:9},(_,i)=>"independent/member_"+i+".bin");
 const raw=paths.map((_,i)=>i===0?Uint8Array.of(0,255,128,1):Uint8Array.from({length:i},(_,j)=>(i*41+j)&255));
 const gz=raw.map(a=>{const x=new B.Bits();B.storedBlock(x,a,true);return B.wrap(a,x.bytes());});
 const descriptors=paths.map((path,i)=>({path,bytes:raw[i].length,sha256:H.sha256bytes(raw[i]),encoding:"gzip+base64",compressed_bytes:gz[i].length,compressed_sha256:H.sha256bytes(gz[i]),chunks:1,crc32:B.crc(raw[i]).toString(16).padStart(8,"0"),original_zip_mode:420,original_zip_mode_raw:33188,original_permission_mode:420}));
 const records=[];for(let i=0;i<9;i++)records.push({kind:"file",...descriptors[i]},{kind:"chunk",path:paths[i],index:0,offset:0,bytes:gz[i].length,sha256:H.sha256bytes(gz[i]),base64:b64(gz[i])});
 records.push({kind:"complete",scope:"POST_PRESERVATION_BYTE_PROJECTION",projection_schema:"p196-evidence-gzip-base64-v1",raw_bytes:raw.reduce((n,a)=>n+a.length,0),compressed_bytes:gz.reduce((n,a)=>n+a.length,0),files:descriptors,expected_paths:paths.slice().sort(),missing_files:[],transport_complete:true,all_expected_members_present:true,original_inner_archive:{bytes:100,sha256:H.sha256bytes(H.utf8("independent synthetic archive binding, not an archive"))},recorded_job_status:"success",native_acceptance_claimed:false,projected_partial_objects_are_not_accepted:true,native_proof_processes:0,extractor_network_requests:0,hosted_same_artifact_downloads:0,original_provider_acquisition_requests:0});
 const expected={paths,bindings:{[paths[0]]:{bytes:raw[0].length,sha256:H.sha256bytes(raw[0])}}};
 const clone=x=>JSON.parse(JSON.stringify(x)),encode=r=>r.map(x=>"2026-01-01T00:00:00Z P196_EVIDENCE_JSON "+JSON.stringify(x)).join("\n")+"\n";
 const output=C.decodeCompactProjection(encode(records),H,expected);
 add("projection_independent_nine_small_members",output.receipt.file_count===9&&output.receipt.chunk_count===9&&output.receipt.native_acceptance===false);
 for(let i=0;i<9;i++)add("projection_independent_raw_identity_"+i,same(C.compactBase64Decode(output.files[i].base64,raw[i].length),raw[i])&&output.files[i].sha256===descriptors[i].sha256);
 const mutate=(name,fn,e=expected)=>{const r=clone(records);fn(r);reject("projection_reject_"+name,()=>C.decodeCompactProjection(encode(r),H,e));};
 const file=r=>r.find(x=>x.kind==="file"),chunk=r=>r.find(x=>x.kind==="chunk"),end=r=>r.find(x=>x.kind==="complete");

 mutate("orphan_chunk",r=>r.push({...chunk(r),path:"outside.bin"}));
 mutate("duplicate_file",r=>r.push(clone(file(r))));
 mutate("unknown_record",r=>r.push({kind:"unknown"}));
 mutate("projection_error",r=>r.push({kind:"projection_error",message:"synthetic"}));
 mutate("native_acceptance_claim",r=>end(r).native_acceptance_claimed=true);
 mutate("partial_objects_accepted",r=>end(r).projected_partial_objects_are_not_accepted=false);
 for(const k of ["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"])mutate("nonzero_"+k,r=>end(r)[k]=1);
 mutate("unknown_status",r=>end(r).recorded_job_status="pending");
 mutate("duplicate_terminal",r=>r.push(clone(end(r))));
 mutate("missing_terminal",r=>r.splice(r.findIndex(x=>x.kind==="complete"),1));
 mutate("descriptor_join",r=>end(r).files[0].sha256="0".repeat(64));
 mutate("digest_uppercase",r=>file(r).sha256=file(r).sha256.toUpperCase());
 mutate("gzip_encoding_mismatch",r=>file(r).encoding="base64");
 mutate("raw_size_fraction",r=>file(r).bytes=1.5);
 mutate("raw_size_negative",r=>file(r).bytes=-1);
 mutate("compressed_size_too_small",r=>file(r).compressed_bytes=19);
 mutate("chunk_index_string",r=>chunk(r).index="0");
 mutate("chunk_offset_wrong",r=>chunk(r).offset=1);
 mutate("chunk_bytes_wrong",r=>chunk(r).bytes+=1);
 mutate("chunk_sha_wrong",r=>chunk(r).sha256="0".repeat(64));
 mutate("raw_total_wrong",r=>end(r).raw_bytes+=1);
 mutate("compressed_total_wrong",r=>end(r).compressed_bytes+=1);
 mutate("archive_bytes_missing",r=>delete end(r).original_inner_archive.bytes);
 mutate("archive_digest_invalid",r=>end(r).original_inner_archive.sha256="invalid");
 mutate("fixed_expected_hash_mismatch",()=>{}, {paths,bindings:{[paths[0]]:{bytes:raw[0].length,sha256:"0".repeat(64)}}});
 for(const mode of [40960+420,16384+493,49152+420,65536,-1,33188.5])mutate("unsafe_raw_mode_"+mode,r=>file(r).original_zip_mode_raw=mode);
 mutate("legacy_permission_disagreement",r=>file(r).original_zip_mode=384);
 mutate("permission_disagreement",r=>file(r).original_permission_mode=384);
 for(const mode of [420,33188,33261,0]){const r=clone(records);file(r).original_zip_mode_raw=mode;file(r).original_permission_mode=mode&4095;file(r).original_zip_mode=mode&4095;end(r).files[0]=Object.fromEntries(Object.entries(file(r)).filter(([k])=>k!=="kind"));const d=C.decodeCompactProjection(encode(r),H,expected);add("projection_preserves_regular_or_legacy_mode_"+mode,d.files[0].original_zip_mode_raw===mode&&d.files[0].original_permission_mode===(mode&4095));}
 function absent(r,status){const p=paths[8],d=end(r).files.find(x=>x.path===p);for(let i=r.length-1;i>=0;i--)if(r[i].path===p)r.splice(i,1);const e=end(r);e.files=e.files.filter(x=>x.path!==p);e.missing_files=[{path:p,reason:"absent_from_preserved_original"}];e.raw_bytes-=d.bytes;e.compressed_bytes-=d.compressed_bytes;e.all_expected_members_present=false;e.recorded_job_status=status;}
 mutate("successful_missing_evidence",r=>absent(r,"success"));
 for(const status of ["failure","cancelled"]){const r=clone(records);absent(r,status);const d=C.decodeCompactProjection(encode(r),H,expected);add("projection_honest_missing_"+status,d.receipt.file_count===8&&d.receipt.missing_files.length===1&&d.receipt.native_acceptance===false);}
 mutate("duplicate_missing",r=>{absent(r,"failure");end(r).missing_files.push(clone(end(r).missing_files[0]));});
 mutate("missing_reason_false",r=>{absent(r,"failure");end(r).missing_files[0].reason="omitted";});
 mutate("presence_flag_false",r=>end(r).all_expected_members_present=false);
 mutate("expected_partition_false",r=>{absent(r,"failure");end(r).missing_files=[];});
 for(const badPath of ["/absolute","x/../escape","x//empty","x\\windows","x/./dot","x\u0000nul"]){const r=clone(records),e=clone(expected),old=paths[1];e.paths[1]=badPath;for(const x of r)if(x.path===old)x.path=badPath;end(r).expected_paths=e.paths.slice().sort();end(r).files[1].path=badPath;reject("projection_reject_path_"+JSON.stringify(badPath),()=>C.decodeCompactProjection(encode(r),H,e));}
 reject("projection_reject_malformed_json",()=>C.decodeCompactProjection(encode(records)+"P196_EVIDENCE_JSON {invalid}\n",H,expected));
 const ordered=C.decodeCompactProjection(encode(clone(records).reverse()),H,expected);add("projection_record_order_independent_exact_join",ordered.receipt.file_count===9&&ordered.receipt.native_acceptance===false);
 const echo=C.decodeCompactProjection("P196_EVIDENCE_JSON 'literal echo'\n"+encode(records),H,expected);add("projection_ignores_and_counts_shell_echo",echo.receipt.echoes===1);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,qualifications:["Synthetic protocol fixtures carry synthetic archive metadata; this suite does not establish custody or native acceptance.","The gzip subset requires flags zero and one member. Nonzero optional flags and concatenated members are intentionally rejected.","A separate retained observation documents acceptance of incomplete Huffman trees outside the zlib profile."]};
}

"use strict";
function assessIncompleteTreeQualification(C,H,B) {
 const f=B.observation[0],checks=[],add=(name,pass,details={})=>checks.push({name,pass:!!pass,...details});
 const reject=(name,fn)=>{let e=null;try{fn();}catch(x){e=String(x);}add(name,e!==null,{rejection:e});};
 const d=C.gunzipCompactBounded(f.gzip,f.expectedBytes),raw=C.compactBytesFingerprint(d.bytes,H),compressed=C.compactBytesFingerprint(f.gzip,H);
 const canonical=B.valid.find(x=>x.name==="fixed_A_reference"),canonicalDecoded=C.gunzipCompactBounded(canonical.gzip,1);
 add("observed_incomplete_tree_decodes_exact_A",d.bytes.length===1&&d.bytes[0]===65);
 add("incomplete_tree_retains_raw_CRC",d.crc32==="d3d99e8b");
 add("incomplete_tree_retains_raw_SHA",raw.sha256===H.sha256bytes(Uint8Array.of(65)));
 add("alternate_encoding_same_raw_bytes",canonicalDecoded.bytes.length===1&&canonicalDecoded.bytes[0]===d.bytes[0]);
 add("alternate_encoding_distinct_compressed_identity",compressed.sha256!==H.sha256bytes(canonical.gzip));
 const crc=f.gzip.slice();crc[crc.length-8]^=1;reject("incomplete_tree_corrupt_CRC_rejected",()=>C.gunzipCompactBounded(crc,1));
 reject("incomplete_tree_wrong_declared_size_rejected",()=>C.gunzipCompactBounded(f.gzip,2));
 reject("incomplete_tree_raw_limit_rejected",()=>C.gunzipCompactBounded(f.gzip,1,0));
 reject("incomplete_tree_compressed_limit_rejected",()=>C.gunzipCompactBounded(f.gzip,1,16,20));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_QUALIFIED":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),fixture:{name:f.name,gzip_hex:Array.from(f.gzip,x=>x.toString(16).padStart(2,"0")).join(""),compressed,decoded:raw,crc32:d.crc32},qualification:"The frozen decoder accepts some incomplete Huffman trees rejected by zlib 1.3.1. This is a syntax-permissiveness difference, not equivalence to zlib's malformed-stream rejection. It does not bypass the decoder's fixed output allocation, exact byte count, CRC, protocol compressed/raw SHA, safe-mode, expected-source/audit or presence checks. The current exporter emits ordinary Python gzip streams. No candidate byte was modified.",archive_identity_limit:"The decoder checks and preserves projected bytes and the reported sealed archive identity. It does not independently recompute the whole original archive digest from the projected subset; final custody and native admission remain separate."};
}

"use strict";
function verifyCompactDecoderInputs(F,metadata,H,binaryReadback,authorText) {
 const rows=Object.keys(F).sort().map(path=>({path,...H.fingerprint(F[path])}));
 const actual=metadata.packet_tree,raw=actual.tree.filter(e=>e.type==="blob"),checks=[];
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("candidate_raw_commit",metadata.commit.sha==="92f0241de82585ca0a84ef4f6358eec040291677");
 add("candidate_sole_parent",metadata.commit.parents.length===1&&metadata.commit.parents[0].sha==="93a8d535557163b70f457ecc4502afe3dddc7f0a");
 add("candidate_raw_tree",metadata.commit.tree.sha==="789a738c69eb584f4e422ad857b7a1293cf58a16");
 add("packet_not_truncated",actual.truncated===false);
 add("packet_exact_20_blobs",raw.length===20);
 add("packet_merkle_matches",actual.sha===H.buildGitTree(rows,H).sha);
 for(const row of rows){const r=raw.find(x=>x.path===row.path);add("whole_body:"+row.path,!!r&&r.mode===row.mode&&r.size===row.bytes&&r.sha===row.git_blob_sha1);}
 const changed=metadata.changes;
 add("exact_20_additions",changed.length===20&&changed.every(r=>r.status==="added"));
 for(const row of rows)add("current_change_path:"+row.path,changed.some(x=>x.filename==="research/checkpoints/f86-seventeenth-compact-original-projection-20261225/"+row.path&&x.sha===row.git_blob_sha1));
 add("decoded_author_report_equal",authorText===F["DATA_REPORT.json"]);
 const b=binaryReadback,ref=JSON.parse(F["INPUT_RECIPE.json"]).external_binary;
 add("external_saved_original_binary_full_binding",b.complete===true&&b.bytes===ref.bytes&&b.sha256===ref.sha256&&b.git_blob_sha1===ref.git_blob_sha1);
 add("external_read_not_original_endpoint",b.original_endpoint_requests===0);
 add("decoder_exact_required_identity",H.fingerprint(F["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 return {schema:1,status:checks.every(r=>r.pass)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(r=>!r.pass),checks};
}
function composeCompactDecoderDataReport(core,edges,qualification,inputs,author) {
 const checkSets=[core.rows,edges.checks,qualification.checks,inputs.checks],failed=checkSets.flat().filter(x=>!x.pass);
 return {schema:1,status:failed.length===0?"PASS_QUALIFIED_COMPACT_DECODER_DATA":"FAIL",independent_check_count:checkSets.reduce((n,a)=>n+a.length,0),independent_functional_checks:core.rows.length+edges.check_count+qualification.check_count,input_identity_checks:inputs.check_count,author_check_count:Number.isInteger(author.checks)?author.checks:(author.check_count??author.checks?.length??author.rows?.length),failed,deflate_core:core,edge_cases:edges,undersubscribed_tree_qualification:qualification,input_identities:inputs,author_report_exact:true,execution:{environment:"Cloud Functions JavaScript",candidate_Python_exporter:false,Lean:false,controller:false,provider_original_requests:0,branch_ref_actions:0},native_acceptance:false};
}
