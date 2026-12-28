import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const hash=(a,b)=>crypto.createHash(a).update(b).digest("hex");
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){
 const s=read(f.path),n=Buffer.byteLength(s);
 if(n!==f.bytes||hash("sha256",s)!==f.sha256||hash("sha1",Buffer.concat([Buffer.from("blob "+n+"\0"),Buffer.from(s)]))!==f.git_blob)throw Error("identity "+f.path);
}
const pm=JSON.parse(read("parent/RESULT_PARTS.json"));
const raw=pm.parts.map(p=>read("parent/"+p.path)).join("");
if(Buffer.byteLength(raw)!==pm.whole.bytes||hash("sha256",raw)!==pm.whole.sha256)throw Error("whole parent");
const parent=JSON.parse(raw);
for(const key of ["existing","maximum","next"]){
 const binding=JSON.parse(read(key+"/BINDING.json"));
 const input=key==="existing"?{parent,parent_binding:binding}:key==="maximum"?{parent,binding}:{parent,binding,maximum:JSON.parse(read("maximum/RESULT.json"))};
 const actual=new Function("input",read(key+"/COMPARE.js"))(input);
 if(JSON.stringify(actual,null,2)+"\n"!==read(key+"/RESULT.json"))throw Error("diagnostic report "+key);
}
process.stdout.write(JSON.stringify({status:"EXACT_SAVED_COMPARISONS_REPRODUCED",new_transitions:0,old_transition_replays:0,native:0})+"\n");
