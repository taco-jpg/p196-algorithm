import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { execFileSync } from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const readImmutable=(commit,file)=>{
 if(!/^[0-9a-f]{40}$/.test(commit)||typeof file!=="string"||file.startsWith("/")||file.split("/").some(s=>!s||s==="."||s==="..")||/[\0\r\n\\]/.test(file))throw Error("Invalid immutable address");
 return execFileSync("git",["show",commit+":"+file],{encoding:"utf8",maxBuffer:16*1024*1024});
};
const result=Function(read("reproduce_review.js")+"\nreturn reproduceSixReview;")()(read,readImmutable);
process.stdout.write(JSON.stringify(result)+"\n");
