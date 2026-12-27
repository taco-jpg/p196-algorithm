import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(root,name),"utf8");
const run=new Function(read("reproduce_review.js")+"\nreturn reproduceNamespaceRepairReview;")();
process.stdout.write(JSON.stringify(run(read),null,2)+"\n");
