import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";
import vm from "node:vm";
const root=dirname(fileURLToPath(import.meta.url));
const hash=(kind,bytes)=>createHash(kind).update(bytes).digest("hex");
const objectHash=(type,bytes)=>hash("sha1",Buffer.concat([Buffer.from(type+" "+bytes.length+"\0","utf8"),bytes]));
const textPin=text=>{const b=Buffer.from(text,"utf8");return{git_blob:objectHash("blob",b),sha256:hash("sha256",b),bytes:b.length};};
const treeHash=entries=>{
  const sorted=[...entries].sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;});
  const bytes=Buffer.concat(sorted.flatMap(e=>[Buffer.from((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0","utf8"),Buffer.from(e.sha,"hex")]));
  return objectHash("tree",bytes);
};
const manifest=JSON.parse(readFileSync(resolve(root,"INPUT_MANIFEST.json"),"utf8"));
const inputs={};
for(const [key,item]of Object.entries(manifest.inputs)){
  if(item.path.startsWith("/")||item.path.split("/").includes(".."))throw Error("Unsafe input path");
  inputs[key]={pin:{git_blob:item.git_blob,sha256:item.sha256,bytes:item.bytes},text:readFileSync(resolve(root,item.path),"utf8")};
}
const source=readFileSync(resolve(root,"VERIFY_COMPATIBILITY.js"),"utf8");
const verify=vm.runInNewContext("("+source+")",Object.create(null),{timeout:10000});
const result=verify(inputs,{textPin,treeHash});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed!==0)process.exitCode=1;
