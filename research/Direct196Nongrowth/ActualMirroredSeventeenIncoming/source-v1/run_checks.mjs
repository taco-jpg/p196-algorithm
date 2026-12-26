import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import {fileURLToPath} from "node:url";
import {build} from "./build_source.mjs";
import {verify} from "./verify_source.mjs";
const root=path.dirname(fileURLToPath(import.meta.url)),files={};
function visit(dir,prefix=""){for(const item of fs.readdirSync(dir,{withFileTypes:true})){const relative=prefix+item.name,full=path.join(dir,item.name);if(item.isDirectory())visit(full,relative+"/");else files[relative]=fs.readFileSync(full,"utf8");}}
visit(root);
const context={};
vm.runInNewContext(files["BYTE_HASH.js"]+";globalThis.reproductionPin=pin;",context);
const report=verify(files,context.reproductionPin,build);
process.stdout.write(JSON.stringify(report,null,2)+"\n");
if(report.status!=="PASS")process.exitCode=1;
