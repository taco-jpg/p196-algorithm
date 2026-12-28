import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const layout=JSON.parse(read("AuthorInputLayout.json")),raws={};
for(const row of layout.raw_inputs){const s=read(row.path);if(JSON.stringify(pin(s))!==JSON.stringify(row.pin))throw Error("input "+row.key);raws[row.key]=s;}
const b=layout.base;
const input={schema:b.schema,raws,pins:b.pins,oldModule:b.oldModule,oldEndpoint:b.oldEndpoint,selected:b.selected,parentReview:b.parentReview,supplierReview:b.supplierReview,history:b.history};
if(JSON.stringify(pin(JSON.stringify(input,null,2)+"\n"))!==JSON.stringify(layout.whole))throw Error("whole input");
const report=new Function("input",read("AuthorChecker.js"))(input);
process.stdout.write(JSON.stringify(report,null,2)+"\n");
