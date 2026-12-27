import {readFileSync,writeFileSync,existsSync} from "node:fs";
import {createHash} from "node:crypto";
const here=new URL(".",import.meta.url);
const m=JSON.parse(readFileSync(new URL("low_zero_closure.assembly.json",here),"utf8"));
const sha=b=>createHash("sha256").update(b).digest("hex");
const git=b=>createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
const data=Buffer.concat(m.parts.map(p=>{
 const b=readFileSync(new URL(p.path,here));
 if(b.length!==p.bytes||sha(b)!==p.sha256||git(b)!==p.git_blob)throw Error("Part mismatch: "+p.path);
 return b;
}));
if(data.length!==m.bytes||sha(data)!==m.sha256||git(data)!==m.git_blob)throw Error("Whole mismatch");
const target=new URL(m.output,here);
if(existsSync(target)){if(!readFileSync(target).equals(data))throw Error("Existing target differs");}
else writeFileSync(target,data,{flag:"wx"});
console.log(m.output+" verified: "+data.length+" bytes; "+m.sha256);
