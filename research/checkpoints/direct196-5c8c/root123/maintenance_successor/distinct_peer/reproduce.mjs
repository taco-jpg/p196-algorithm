// Read-only reproduction of the sealed metadata and synthetic-codec review.
// Usage: node reproduce.mjs input_locators.json /owned/exact-text-blob-cache /owned/new-review-output
// Cache filenames are <git_blob>.txt. Acquire only the referenced physical text blobs.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const [indexFile,cache,outDir]=process.argv.slice(2);
if(!indexFile||!cache||!outDir)throw Error("Expected input index, exact text cache and fresh output directory");
const digest=(algo,b)=>crypto.createHash(algo).update(b).digest("hex");
const H={
 utf8:s=>Array.from(Buffer.from(s,"utf8")),
 sha1:b=>digest("sha1",Buffer.from(b)),
 pin:s=>{const b=typeof s==="string"?Buffer.from(s,"utf8"):Buffer.from(s);return {bytes:b.length,sha256:digest("sha256",b),blob:digest("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))};}
};
function read(p){
 const b=fs.readFileSync(path.join(cache,p.git_blob+".txt")),v=H.pin(b);
 if(v.bytes!==p.bytes||v.sha256!==p.sha256||v.blob!==p.git_blob)throw Error("Exact input identity mismatch: "+p.git_blob);
 return b.toString("utf8");
}
const rawIndex=fs.readFileSync(indexFile,"utf8"),X=JSON.parse(rawIndex);
const I={index:rawIndex,map:read(X.subject),files:{},references:{},trees:read(X.trees)};
for(const[n,p]of Object.entries(X.files))I.files[n]=read(p);
for(const[n,p]of Object.entries(X.references))I.references[n]=read(p);
const review=new Function(fs.readFileSync(path.join(import.meta.dirname,"review.js"),"utf8")+"\nreturn review120;")();
const codec=new Function(fs.readFileSync(path.join(import.meta.dirname,"codec_check.js"),"utf8")+"\nreturn reviewCatalogCodec120;")();
const result=review(I,H),M=JSON.parse(I.map),fixtures=codec(I.files[M.packet_path+"/hosted/decode_catalog_logs.js"],H);
fs.mkdirSync(outDir,{recursive:false});
fs.writeFileSync(path.join(outDir,"actual_checks.json"),JSON.stringify(result,null,2)+"\n",{flag:"wx"});
fs.writeFileSync(path.join(outDir,"codec_checks.json"),JSON.stringify(fixtures,null,2)+"\n",{flag:"wx"});
console.log(JSON.stringify({controller:{passed:result.passed,failed:result.failed},codec:{passed:fixtures.passed,failed:fixtures.failed},findings:result.findings.map(x=>x.id),native:0,maintenance:0,refs:0}));
process.exitCode=result.failed?2:0;
