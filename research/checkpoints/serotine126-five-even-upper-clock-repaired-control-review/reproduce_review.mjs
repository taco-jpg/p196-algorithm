import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(root,n),"utf8");
const reproduce=new Function(read("reproduce_review.js")+"\nreturn reproduceRecoveredReview;")();
process.stdout.write(JSON.stringify(reproduce(read),null,2)+"\n");
