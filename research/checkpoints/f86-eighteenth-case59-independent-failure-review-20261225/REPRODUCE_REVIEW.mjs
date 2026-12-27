import fs from "node:fs";
import path from "node:path";
const [root,out,...options]=process.argv.slice(2);
if(!root||!out)throw Error("Usage: node REPRODUCE_REVIEW.mjs PACKET OUTPUT_JSON [--decode]");
const recipe=JSON.parse(fs.readFileSync(path.join(root,"DATA_INPUT_RECIPE.json"),"utf8"));
const files=Object.fromEntries(recipe.input_paths.map(p=>[p,fs.readFileSync(path.join(root,p),"utf8")]));
const H=eval(files["HASH_HELPERS.js"]+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const C=eval(files["COMPACT_PROJECTION_CODEC.js"]+"\n({compactCRC32,decodeCompactProjection,compactBase64Decode,compactUTF8})");
if(options.includes("--decode")){
 const E=JSON.parse(files["CONTEXT.json"]);
 const decoded=C.decodeCompactProjection(files["original/CASE59_ORIGINAL_LOG.txt"],H,E.compact_decoder.expected_projection);
 if(H.canon(decoded.receipt)!==H.canon(JSON.parse(files["INDEPENDENT_DECODER_RECEIPT.json"])))throw Error("Decoder receipt mismatch");
 for(const r of decoded.files){const text=C.compactUTF8(C.compactBase64Decode(r.base64,r.bytes));if(files["custody/original/"+r.path]!==text)throw Error("Decoded member mismatch: "+r.path);}
}
const verify=eval(files["VERIFY_TIMEOUT_EVIDENCE.js"]+"\nverifyCase59TimeoutEvidence");
const report=verify(files,H,C),text=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(out,text);
if(report.failed.length||report.check_count!==238)throw Error("Evidence predicates failed");
if(text!==fs.readFileSync(path.join(root,"INDEPENDENT_DATA_CHECKS.json"),"utf8"))throw Error("Whole report mismatch");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,report:H.fingerprint(text),decoder_reproduced:options.includes("--decode"),native_executions:0,original_requests:0})+"\n");
