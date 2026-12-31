import {readFileSync} from "node:fs";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
const root=resolve(dirname(fileURLToPath(import.meta.url)),"..");
const paths=JSON.parse(readFileSync(resolve(root,"checks/input_paths.json"),"utf8"));
const files=Object.fromEntries(paths.map(p=>[p,readFileSync(resolve(root,p),"utf8")]));
const run=(new Function(files["checks/author_checks.js"]))();
process.stdout.write(JSON.stringify(run(files),null,2)+"\n");
