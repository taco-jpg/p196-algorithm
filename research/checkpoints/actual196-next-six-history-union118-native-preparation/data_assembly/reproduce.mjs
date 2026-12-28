import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {resolve} from "node:path";
import {checkWidthElevenReceivedData} from "./check_received_metadata.mjs";
const dir=fileURLToPath(new URL(".",import.meta.url)),repo=process.argv[2],read=p=>readFileSync(resolve(dir,p),"utf8");
if(!repo)throw Error("Usage: node data_assembly/reproduce.mjs /path/to/existing/repository");
function H(t){const b=Buffer.from(t,"utf8"),d=(a,x)=>createHash(a).update(x).digest("hex");return {bytes:b.length,sha256:d("sha256",b),git_blob:d("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))};}
const manifest=JSON.parse(read("INPUT_REFERENCES.json")),I={ordinary_members:{}};
for(const r of manifest.references){if(!/^[a-f0-9]{40}$/.test(r.commit)||/ORIGINAL.*LOG|\.olean$|\.zip$|\.tar\.gz$/.test(r.path))throw Error("Nonordinary reference");const raw=execFileSync("git",["-C",repo,"show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});if(JSON.stringify(H(raw))!==JSON.stringify(r.pin))throw Error("Whole input identity");if(r.key.startsWith("ordinary_members/"))I.ordinary_members[r.key.slice(17)]=raw;else I[r.key]=raw;}
const result=checkWidthElevenReceivedData(I,H);if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("RECEIVED_METADATA_CHECKS.json"))))throw Error("Complete output differs");process.stdout.write(JSON.stringify(result,null,2)+"\n");
