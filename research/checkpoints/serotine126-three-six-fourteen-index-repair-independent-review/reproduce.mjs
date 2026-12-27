import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(here,name),"utf8");
const run=Function("return ("+read("reproduce_review.js")+")")();
console.log(JSON.stringify(run(read),null,2));
