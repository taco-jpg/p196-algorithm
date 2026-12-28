import {readFileSync} from "node:fs";
import {dirname,resolve,sep} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import vm from "node:vm";
const root=dirname(fileURLToPath(import.meta.url)),hash=(k,b)=>createHash(k).update(b).digest("hex"),git=(kind,b)=>hash("sha1",Buffer.concat([Buffer.from(kind+" "+b.length+"\0"),b]));
const pin=t=>{const b=Buffer.from(t,"utf8");return{git_blob:git("blob",b),sha256:hash("sha256",b),bytes:b.length};};
const treeHash=xs=>git("tree",Buffer.concat([...xs].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;}).flatMap(e=>[Buffer.from((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),Buffer.from(e.sha,"hex")])));
function read(p){if(p.startsWith("/")||p.split("/").some(x=>x===".."||x==="."))throw Error("Unsafe path");const q=resolve(root,p);if(!q.startsWith(root+sep))throw Error("Outside checkpoint");return readFileSync(q,"utf8");}
function check(t,p){const a=pin(t);for(const k of ["git_blob","sha256","bytes"])if(a[k]!==p[k])throw Error("Pin mismatch "+k);return t;}
const spec=JSON.parse(read("VERIFIER_INPUTS.json")),x={};
for(const[n,b]of Object.entries(spec.inputs)){let v=check(read(b.path),b.pin);if(b.mode==="json")v=JSON.parse(v);x[n]=v;}
const code=check(read("VERIFY_STATIC.js"),spec.verifier);
const fn=vm.runInNewContext("("+code+")",Object.create(null),{timeout:10000}),r=fn(x,pin,treeHash);delete r.API;
const output=JSON.stringify(r,null,2)+"\n";check(output,spec.expected_checks);process.stdout.write(output);if(r.failed)process.exitCode=1;
