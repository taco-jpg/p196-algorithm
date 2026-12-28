import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname, join, resolve} from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {checkSource,hashText}=require("./check_source.js");

// BEGIN_REPRODUCIBLE_CORE
export function reproduce(manifest, partTexts) {
  if (partTexts.length !== manifest.part_count) throw Error("part count");
  for (let i = 0; i < partTexts.length; i++) {
    const got=hashText(partTexts[i]), expected=manifest.parts[i];
    for(const key of ["bytes","sha256","git_blob"])if(got[key]!==expected[key])throw Error("part pin "+i+" "+key);
  }
  const text=partTexts.join(""), got=hashText(text);
  for(const key of ["bytes","sha256","git_blob"])if(got[key]!==manifest.input[key])throw Error("whole input pin "+key);
  const input=JSON.parse(text);
  return checkSource(input);
}
// END_REPRODUCIBLE_CORE

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  const here=dirname(fileURLToPath(import.meta.url));
  const manifest=JSON.parse(readFileSync(join(here,"AUTHOR_INPUTS_MANIFEST.json"),"utf8"));
  const parts=manifest.parts.map(p=>readFileSync(join(here,p.path),"utf8"));
  const result=reproduce(manifest,parts);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  if(result.checks_failed)process.exitCode=1;
}
