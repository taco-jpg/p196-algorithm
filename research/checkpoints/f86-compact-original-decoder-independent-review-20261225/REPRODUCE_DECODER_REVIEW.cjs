#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),vm=require("node:vm");
const [candidateDir,savedBinaryPath,outputDir]=process.argv.slice(2);
if(!candidateDir||!savedBinaryPath||!outputDir)throw Error("usage: node REPRODUCE_DECODER_REVIEW.cjs CANDIDATE_DIR EXISTING_SAVED_BINARY OUTPUT_DIR");
const reviewDir=__dirname,read=(base,p)=>fs.readFileSync(path.join(base,p),"utf8");
const bindings=JSON.parse(read(reviewDir,"INPUT_BINDINGS.json")),F={};
for(const row of bindings.candidate_bodies){
 const b=fs.readFileSync(path.join(candidateDir,row.path));
 const sha256=crypto.createHash("sha256").update(b).digest("hex");
 const git=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
 if(b.length!==row.bytes||sha256!==row.sha256||git!==row.git_blob_sha1)throw Error("input binding "+row.path);
 F[row.path]=b.toString("utf8");
 if(!Buffer.from(F[row.path],"utf8").equals(b))throw Error("non-UTF8 input "+row.path);
}
const object=fs.readFileSync(savedBinaryPath),objectRow=bindings.external_saved_binary;
const objectSHA=crypto.createHash("sha256").update(object).digest("hex"),objectGit=crypto.createHash("sha1").update(Buffer.from("blob "+object.length+"\0")).update(object).digest("hex");
if(object.length!==objectRow.bytes||objectSHA!==objectRow.sha256||objectGit!==objectRow.git_blob_sha1)throw Error("existing binary identity");
const H=vm.runInNewContext(F["HASH_HELPERS.js"]+"\n({utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon})",{Uint8Array,Uint16Array,Int32Array,Map,Set});
const C=vm.runInNewContext(F["COMPACT_PROJECTION_CODEC.js"]+"\n({compactCRC32,compactBase64Decode,compactBase64Encode,compactBytesFingerprint,compactUTF8,gunzipCompactBounded,decodeCompactProjection})",{Uint8Array,Uint16Array,Int32Array,Map,Set});
const tests=vm.runInNewContext(read(reviewDir,"INDEPENDENT_DECODER_TESTS.js")+"\n({makeIndependentCodecFixtures,runIndependentDeflateCore,runIndependentCodecEdges,assessIncompleteTreeQualification,verifyCompactDecoderInputs,composeCompactDecoderDataReport})",{Uint8Array,Uint16Array,Int32Array,Map,Set});
const authorFn=vm.runInNewContext(F["COMPACT_TRANSPORT_TESTS.js"]+"\nrunCompactTransportTests",{Uint8Array,Uint16Array,Int32Array,Map,Set});
const author=authorFn({...F,"ORIGINAL51_NEW_OBJECT.base64":object.toString("base64")},C,H),authorText=JSON.stringify(author,null,2)+"\n";
if(authorText!==F["DATA_REPORT.json"])throw Error("author report mismatch");
const B=tests.makeIndependentCodecFixtures(),core=tests.runIndependentDeflateCore(C,H,B),edges=tests.runIndependentCodecEdges(C,H,B),qualification=tests.assessIncompleteTreeQualification(C,H,B);
const metadata=JSON.parse(read(reviewDir,"ACTUAL_INPUT_GIT.json")),binaryReadback={bytes:object.length,sha256:objectSHA,git_blob_sha1:objectGit,complete:true,original_endpoint_requests:0};
const input=tests.verifyCompactDecoderInputs(F,metadata,H,binaryReadback,authorText);
const report=tests.composeCompactDecoderDataReport(core,edges,qualification,input,author),body=JSON.stringify(report,null,2)+"\n";
if(body!==read(reviewDir,"INDEPENDENT_DATA_REPORT.json"))throw Error("independent report mismatch");
if(report.failed.length)throw Error("independent DATA failure");
fs.mkdirSync(outputDir,{recursive:true});
fs.writeFileSync(path.join(outputDir,"REPRODUCED_INDEPENDENT_DATA_REPORT.json"),body);
fs.writeFileSync(path.join(outputDir,"REPRODUCED_AUTHOR_DATA_REPORT.json"),authorText);
process.stdout.write(JSON.stringify({status:report.status,independent_checks:report.independent_check_count,author_checks:report.author_check_count,sha256:crypto.createHash("sha256").update(body).digest("hex"),native_acceptance:false})+"\n");
