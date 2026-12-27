import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const gate=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"..");
const read=name=>fs.readFileSync(path.join(gate,name),"utf8");
const reproduce=new Function(read("preparation/reproduce_three_five_thirteen_profiles.js")+"\nreturn reproduceThreeFiveThirteen;")();
process.stdout.write(JSON.stringify(reproduce(read),null,2)+"\n");
