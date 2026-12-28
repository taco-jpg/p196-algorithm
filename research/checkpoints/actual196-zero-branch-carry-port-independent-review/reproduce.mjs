import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {checkGenuine} from "./check_current.mjs";
const input=JSON.parse(readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8")),repo=process.argv[2]||process.cwd();
const H=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const texts={};for(const[n,p]of Object.entries(input.references)){const s=execFileSync("git",["show",p.commit+":"+p.path],{cwd:repo,maxBuffer:16*1024*1024}).toString("utf8"),q=H(s);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error("Whole input mismatch "+p.path);texts[n]=s;}
const out=checkGenuine(texts,H),failed=out.checks.filter(c=>!c.pass);console.log(JSON.stringify({passed:out.checks.length-failed.length,failed:failed.length,failures:failed},null,2));if(failed.length)process.exitCode=1;
