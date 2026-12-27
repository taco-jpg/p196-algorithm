import {readFileSync} from "node:fs";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import vm from "node:vm";
const root=dirname(fileURLToPath(import.meta.url));
const hash=(kind,b)=>createHash(kind).update(b).digest("hex");
const git=(kind,b)=>hash("sha1",Buffer.concat([Buffer.from(kind+" "+b.length+"\0"),b]));
const pin=t=>{const b=Buffer.from(t,"utf8");return{git_blob:git("blob",b),sha256:hash("sha256",b),bytes:b.length};};
const treeHash=xs=>git("tree",Buffer.concat([...xs].sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;}).flatMap(x=>[Buffer.from((x.mode==="040000"?"40000":x.mode)+" "+x.path+"\0"),Buffer.from(x.sha,"hex")])));
const binding=JSON.parse(readFileSync(resolve(root,"VERIFIER_INPUT_BINDINGS.json"),"utf8")),input={};
for(const[name,b]of Object.entries(binding)){
if(b.path.startsWith("/")||b.path.split("/").includes(".."))throw Error("Unsafe path");
let v=readFileSync(resolve(root,b.path),"utf8");if(b.mode==="json")v=JSON.parse(v);
for(const key of b.select||[])v=v[key];input[name]=v;
}
const fn=vm.runInNewContext("("+readFileSync(resolve(root,"VERIFY_SOURCE.js"),"utf8")+")",Object.create(null),{timeout:10000});
const result=fn(input,pin,treeHash);delete result.API;
process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
