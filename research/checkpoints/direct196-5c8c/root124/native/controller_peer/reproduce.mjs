import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const inputRoot=path.resolve(process.argv[2]||path.join(here,"blobs"));
const outRoot=path.resolve(process.argv[3]||path.join(here,"reproduction"));
const read=p=>new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(p));
const H=new Function(read(path.join(here,"integrity.js"))+";return {pin,utf8,sha1};")();
const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
function exact(s,p,label){if(JSON.stringify(norm(H.pin(s)))!==JSON.stringify(norm(p)))throw Error("Exact input mismatch: "+label);}
const inputText=read(path.join(here,"inputs.json"));
exact(inputText,{bytes:21781,sha256:"daa36ef5a111d9808c147cac232e9758228708cffcbb69d4bdae9e6c3df4ac94",git_blob:"b296528f0a08327ddc530a9875c910707adbd828"},"inputs.json");
const I=JSON.parse(inputText),X={};
for(const r of I.files){const s=read(path.join(inputRoot,(r.git_blob||r.blob)+".txt"));exact(s,r,r.key);X[r.key]=s;}
const Z=JSON.parse(read(path.join(here,"seal_inputs.json")));
for(const r of Z.files){const s=read(path.join(inputRoot,(r.git_blob||r.blob)+".txt"));exact(s,r,r.key);X[r.key]=s;}
const primary=new Function(read(path.join(here,"checker.mjs"))+";return reviewControl128;")()(X,I,H);
const seal=new Function(read(path.join(here,"seal_checker.mjs"))+";return reviewFinalSeal;")()(X,H);
fs.mkdirSync(outRoot,{recursive:true});
fs.writeFileSync(path.join(outRoot,"checks.actual.json"),JSON.stringify(primary,null,2)+"\n");
fs.writeFileSync(path.join(outRoot,"seal_checks.actual.json"),JSON.stringify(seal,null,2)+"\n");
console.log(JSON.stringify({primary:{passed:primary.passed,failed:primary.failed},seal:{passed:seal.passed,failed:seal.failed},native_actions:0}));
if(primary.failed||seal.failed)process.exitCode=2;
