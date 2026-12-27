"use strict";
// One original target, one bounded decoder invocation. No provider or proof calls.
const fs=require("fs"),crypto=require("crypto"),vm=require("vm");
const root="/workspace/scratch/d13-packet-c0-first17-source02-original";
const moduleName="P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar";
const decoderPath="/workspace/scratch/d13-frontier-reusable-bridge3-intake/ORIGINAL_BYTE_DECODER.js";
const pin=b=>({blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),sha256:crypto.createHash("sha256").update(b).digest("hex"),bytes:b.length});
const emit=(name,value)=>{const text=JSON.stringify(value,null,2)+"\n";fs.writeFileSync(root+"/"+name,text,{flag:"wx"});return pin(Buffer.from(text));};
const state=JSON.parse(fs.readFileSync(root+"/INTAKE_STATE04_DECODE_RESERVED.json","utf8"));
const slot=state.targets[moduleName];
if(!state.decode_guard_durable_required||!slot.decode_consumed||slot.decode_invocations!==0||slot.carrier_requests!==1)throw Error("Closed carrier and consumed decode reservation required");
if(fs.existsSync(root+"/DECODE_ENTERED.json")||fs.existsSync(root+"/BYTE_TARGET0.json"))throw Error("Decode slot already entered; no retry");
const carrier=fs.readFileSync(root+"/ORIGINAL_TARGET0.olean.gz.b64");
const carrierPin=pin(carrier);
if(carrierPin.blob!=="a119e53bc2f91856fab260a61a240e69677c216a"||carrierPin.sha256!=="0e957b1113a71e9bfd5e458b77da2a7d7aacede2a2ee7fb531f91c871f6d3805"||carrierPin.bytes!==413903)throw Error("Saved original carrier identity");
const source=fs.readFileSync(decoderPath),decoderPin=pin(source);
if(decoderPin.blob!=="417124e32efab4fcec131e10af84109e984fa28c"||decoderPin.sha256!=="53bb18ee4e63394c3023f9ec382d17a49089ae39ee9e72c1b54fa85809e41c59"||decoderPin.bytes!==6704)throw Error("Exact existing decoder source required");
const context={};vm.runInNewContext(source.toString("utf8"),context);
emit("DECODE_ENTERED.json",{schema:"p196.original-object.decode-entered.v1",module:moduleName,run_id:52030366737,job_id:160875104844,attempt:1,carrier:carrierPin,decoder:decoderPin,driver:pin(fs.readFileSync(__filename)),decode_invocations:1,retry_budget:0,old_object_acquisitions:0,proof_calls:0});
try{
 const decoder=context.originalObjectByteDecoder();
 const gzip=decoder.base64(carrier.toString("utf8"));
 fs.writeFileSync(root+"/ORIGINAL_TARGET0.olean.gz",Buffer.from(gzip),{flag:"wx"});
 const gzipSha=context.sha256Bytes(gzip);
 if(gzip.length!==310420||gzipSha!=="7135ffb1dbc301fdcb6e791166efdadc914995c09172a7e74c2dec4fd48f9452")throw Error("Original gzip identity");
 const decoded=decoder.gunzip(gzip,930048);
 fs.writeFileSync(root+"/ORIGINAL_TARGET0.olean",Buffer.from(decoded.bytes),{flag:"wx"});
 emit("DECODE_RETURNED.json",{schema:"p196.original-object.decode-returned.v1",module:moduleName,decode_invocations:1,object_bytes:decoded.bytes.length,gzip_bytes:decoded.compressed_bytes,crc32:decoded.crc32,deflate_symbols:decoded.deflate_symbols,first_return_saved_before_object_hash:true});
 const objectSha=context.sha256Bytes(decoded.bytes);
 if(decoded.bytes.length!==930048||objectSha!=="f50e97ec9300ee80d288d8ba8d16f1867b41d1c381c4feae48bd46d324156806")throw Error("Original object identity");
 const sourcePin={blob:"1857e439807577a713bf1032b0cb3f0a1457c90b",sha256:"2c4f417e921e23bb8b600fd2ce682f79d82f38798026c9a2d82aa8fa98e5adb8",bytes:6108};
 const receipt={schema:"p196.original-target-byte-intake.v1",status:"PASS",module:moduleName,run_id:52030366737,run_attempt:1,job_id:160875104844,source_commit:"221d11a29e69c04b6299132f07c25a849ffa7e6c",receipt_commit:"526b5428b2a7d78a02a973f7d582ebda72673b04",source:sourcePin,carrier:carrierPin,gzip:{sha256:gzipSha,bytes:gzip.length},object:{sha256:objectSha,bytes:decoded.bytes.length},crc32:decoded.crc32,deflate_symbols:decoded.deflate_symbols,decoder:decoderPin,decoder_contract:"originalObjectByteDecoder().base64 then gunzip(expectedBytes), with unchanged sha256Bytes",driver:pin(fs.readFileSync(__filename)),bounded_object_limit:33554432,encoded_carrier_requests:1,decode_invocations:1,first_response_preserved:true,first_decoded_bytes_preserved:true,original_log_requests:1,old_objects_acquired:0,old_objects_decoded:0,compiler_calls:0,replay_calls:0,query_calls:0,ref_actions:0};
 const resultPin=emit("BYTE_TARGET0.json",receipt);
 console.log(JSON.stringify({status:receipt.status,module:moduleName,object:receipt.object,gzip:receipt.gzip,crc32:receipt.crc32,byte_receipt:resultPin,carrier_requests:1,decode_invocations:1}));
}catch(error){emit("DECODE_FAILED.json",{schema:"p196.original-object.decode-failure.v1",status:"FAILED_NO_RETRY",module:moduleName,decode_invocations:1,error:String(error),stack:error.stack});throw error;}
