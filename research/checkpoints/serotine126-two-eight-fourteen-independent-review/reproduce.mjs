import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(dir,name),"utf8");
const reproduce=Function(read("reproduce_static.js")+";return reproduceReview;")();
process.stdout.write(JSON.stringify(reproduce(read),null,2)+"\n");
