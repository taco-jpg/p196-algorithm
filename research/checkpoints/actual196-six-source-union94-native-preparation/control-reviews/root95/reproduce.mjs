import fs from "node:fs";
import crypto from "node:crypto";
import review from "./check_control.mjs";
const base=new URL(".",import.meta.url);
const hash=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex")};};
const manifest=JSON.parse(fs.readFileSync(new URL("INPUT_MANIFEST.json",base),"utf8"));
const parts=manifest.parts.map(p=>{const s=fs.readFileSync(new URL(p.path,base),"utf8");const h=hash(s);if(h.bytes!==p.bytes||h.sha256!==p.sha256)throw Error(p.path);return s;});
const input=parts.join("");if(hash(input).sha256!==manifest.whole.sha256)throw Error("input");
const result=review(JSON.parse(input),hash);console.log(JSON.stringify(result,null,2));if(result.checks_failed)process.exitCode=1;
