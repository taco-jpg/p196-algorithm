import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname,join,resolve} from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {checkSource,H}=require("./check_source.js");
export function reproduce(root) {
 const manifest=JSON.parse(readFileSync(join(root,"AUTHOR_INPUTS_MANIFEST.json"),"utf8"));
 const complete=manifest.parts.map(part=>{const t=readFileSync(join(root,part.path),"utf8"),p=H(t);if(p.bytes!==part.bytes||p.sha256!==part.sha256||p.git_blob!==part.git_blob)throw Error("Input part mismatch "+part.path);return t;}).join("");
 const p=H(complete);if(p.bytes!==manifest.input.bytes||p.sha256!==manifest.input.sha256||p.git_blob!==manifest.input.git_blob)throw Error("Whole author input mismatch");
 return checkSource(JSON.parse(complete));
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const result=reproduce(process.argv[2]?resolve(process.argv[2]):dirname(fileURLToPath(import.meta.url)));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.checks_failed)process.exitCode=1;
}
