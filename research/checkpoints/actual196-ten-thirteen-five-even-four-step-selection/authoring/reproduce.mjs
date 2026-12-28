import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {checkAuthor} from "./check_source.mjs";
const here=dirname(fileURLToPath(import.meta.url)),I=JSON.parse(readFileSync(resolve(here,"INPUTS.json"),"utf8"));
const H=text=>{const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const T={api:readFileSync(resolve(here,"../API_BINDINGS.json"),"utf8")};
for(const[k,r]of Object.entries(I.complete_ordinary_references)){T[k]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:8*1024*1024});for(const f of ["bytes","sha256","git_blob"])if(H(T[k])[f]!==r[f])throw Error(k+" "+f);}
const result=checkAuthor(T,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
