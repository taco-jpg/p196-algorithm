import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const repository=path.resolve(process.argv[2]||".");
const local=name=>fs.readFileSync(path.join(here,name),"utf8");
const cache=new Map();
function git(...args){return execFileSync("git",["--no-lazy-fetch","-C",repository,...args],{encoding:"utf8",maxBuffer:64*1024*1024,env:{...process.env,GIT_NO_LAZY_FETCH:"1",GIT_OPTIONAL_LOCKS:"0"}});}
function readImmutable(ref){
 const actual=git("rev-parse","--verify",ref.commit+":"+ref.path).trim();
 if(actual!==ref.git_blob)throw Error("Actual immutable path mismatch: "+ref.commit+":"+ref.path);
 if(!cache.has(actual))cache.set(actual,git("cat-file","blob",actual));
 return cache.get(actual);
}
const run=Function("return ("+local("reproduce_review.js")+")")();
const result=run(local,readImmutable);
console.log(JSON.stringify(result,null,2));
