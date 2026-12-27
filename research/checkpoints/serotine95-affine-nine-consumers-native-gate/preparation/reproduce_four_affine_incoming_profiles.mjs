import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||process.cwd();
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const reproduce=new Function(read("preparation/reproduce_four_affine_incoming_profiles.js")+"\nreturn reproduceFourAffineIncoming;")();
process.stdout.write(JSON.stringify(reproduce(read),null,2)+"\n");
