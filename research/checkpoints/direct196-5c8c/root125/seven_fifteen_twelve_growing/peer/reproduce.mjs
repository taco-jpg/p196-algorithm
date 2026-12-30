import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const norm=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.blob||p.git_blob});
function pin(b){return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function textFile(rel,expected){
 const p=path.resolve(root,rel);if(p!==root&&!p.startsWith(root+path.sep))throw Error("outside packet: "+rel);
 const b=fs.readFileSync(p);if(JSON.stringify(pin(b))!==JSON.stringify(norm(expected)))throw Error("pin mismatch: "+rel);
 const s=new TextDecoder("utf-8",{fatal:true}).decode(b);if(!Buffer.from(s,"utf8").equals(b))throw Error("UTF8 mismatch: "+rel);return s;
}
const checker=textFile("review.mjs",{"bytes":19292,"sha256":"31ccb0f25a1acbf43f89708781178a92509372d8ac70fd70b4631923d51b92a0","blob":"0519367c6acb91afe7d9394ab4b2632e7c8b4c17"});
const indexText=textFile("inputs.json",{"bytes":2672,"sha256":"90a7979351d5e6086715b945cb0fe926d03a499fd4e26ed3d0cad49387a0b6f4","blob":"1300d0c2dba37f570099db489e4e972c84d937f4"});
const integrity=textFile("integrity.js",{"bytes":3027,"sha256":"fddd139648d29b287d65f39b1de973ca3ea6de8b835b8eeb0a16911a0a4c7d80","blob":"c7dcb20debc24beb27582cf4915ddbb644453bbd"});
const I=JSON.parse(indexText),X={};for(const row of I.files)X[row.key]=textFile(row.path,row);
const H=new Function(integrity+";return {pin};")();
const result=new Function(checker+";return review71512;")()(X,I,H);
const serialized=JSON.stringify(result,null,2)+"\n";
const expectedResult={"bytes":226970,"sha256":"392675a5072c4ea1e46f967082b7ab995f581caba9643ad453bcdc559efd98c6","blob":"266af776d87836eaf018777c21f4f71f039d47cb"};
if(JSON.stringify(pin(Buffer.from(serialized,"utf8")))!==JSON.stringify(norm(expectedResult)))throw Error("reproduced result differs from sealed actual result");
fs.writeFileSync(path.join(root,"checks.reproduced.json"),serialized);
process.stdout.write(JSON.stringify({status:result.status,counts:result.counts,pin:pin(Buffer.from(serialized,"utf8"))})+"\n");
if(result.counts.failed)process.exitCode=1;
