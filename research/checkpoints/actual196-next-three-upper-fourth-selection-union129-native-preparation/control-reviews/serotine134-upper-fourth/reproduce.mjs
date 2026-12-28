import fs from "node:fs/promises";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";

const here=path.dirname(fileURLToPath(import.meta.url));
const req=createRequire(import.meta.url);
const manifest=JSON.parse(await fs.readFile(path.join(here,"INPUT_REFERENCES.json"),"utf8"));
const bundle={...manifest,texts:{}};
const cacheDir=process.argv[2]||null;
const headers={Accept:"application/vnd.github+json"};
if(process.env.GITHUB_TOKEN)headers.Authorization="Bearer "+process.env.GITHUB_TOKEN;
for(const ref of manifest.references){
  if(!/^(https:\/\/raw\.githubusercontent\.com\/taco-jpg\/p196-algorithm\/|https:\/\/api\.github\.com\/repos\/taco-jpg\/p196-algorithm\/git\/)/.test(ref.url))throw Error("Unapproved reference URL");
  if(/\.(?:log|tar|tgz|gz|zip|olean)(?:$|\?)/.test(ref.url))throw Error("Opaque or original payload URL forbidden");
  if(cacheDir)bundle.texts[ref.id]=await fs.readFile(path.join(cacheDir,ref.id+".txt"),"utf8");
  else{
    const response=await fetch(ref.url,{headers,redirect:"error"});
    if(!response.ok)throw Error("Ordinary input unavailable: "+ref.id+" HTTP "+response.status);
    const value=await response.text();
    // API metadata is normalized to the complete JSON formatting used by the saved input.
    bundle.texts[ref.id]=ref.input_encoding==="github-api-json-compact" ? JSON.stringify(JSON.parse(value)) : value;
  }
}
const localNames=["hash_runtime.cjs","check_current.cjs","CONTROL_REVIEW.json"];
const local=Object.fromEntries(await Promise.all(localNames.map(async n=>[n,await fs.readFile(path.join(here,n),"utf8")])));
const run=req("./run_returned_review.cjs");
const result=run(bundle,n=>{if(!(n in local))throw Error("Unbound local file "+n);return local[n];});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.source_checks_failed||result.report_checks_failed||result.author_publication_binding_failures||result.ordinary_reference_failures)process.exitCode=1;
