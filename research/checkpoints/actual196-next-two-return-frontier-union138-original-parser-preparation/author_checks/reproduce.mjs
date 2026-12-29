import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here),require=createRequire(import.meta.url);
const manifest=JSON.parse(fs.readFileSync(path.join(here,"INPUTS_MANIFEST.json"),"utf8"));
const names=[...manifest.source_files,...manifest.binding_files,...manifest.references.map(x=>x.file),"author_checks/INPUTS_MANIFEST.json","author_checks/hash_runtime.cjs","author_checks/check_source.cjs","author_checks/CHECKS.json"];
const bodies=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(root,n),"utf8")]));
console.log(JSON.stringify(require("./run_returned_runner.cjs").run(bodies),null,2));
