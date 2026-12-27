import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {resolve,dirname} from "node:path";
const root=resolve(dirname(fileURLToPath(import.meta.url)),"..");
const paths=JSON.parse(readFileSync(resolve(root,"author/REPRODUCTION_FILES.json"),"utf8"));
const files=Object.fromEntries(paths.map(path=>[path,readFileSync(resolve(root,path),"utf8")]));
const run=Function(files["author/reproduce.js"]+";return reproduceThreeReceiver;")();
process.stdout.write(JSON.stringify(run(files))+"\n");
