import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { execFileSync } from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const repo=path.resolve(process.argv[2]||process.cwd());
const readOwn=n=>fs.readFileSync(path.join(here,n),"utf8");
const makeHash=Function("return ("+readOwn("hash_factory.js")+")")();
const H=makeHash(readOwn("streaming_digests.js"),readOwn("hash_text.js"));
const readGit=(commit,file,pin)=>execFileSync("git",["-C",repo,...(commit?["show",commit+":"+file]:["cat-file","blob",pin.git_blob])],{encoding:"utf8",maxBuffer:64*1024*1024});
const run=Function("return ("+readOwn("reproduce_review.js")+")")();
console.log(JSON.stringify(run(readOwn,readGit,H),null,2));

