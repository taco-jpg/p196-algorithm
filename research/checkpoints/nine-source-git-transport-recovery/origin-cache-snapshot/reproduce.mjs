import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const readText=p=>{const f=path.resolve(root,p);if(!f.startsWith(root+path.sep))throw Error("Path outside checkout");return fs.readFileSync(f,"utf8");};
const run=Function(readText("research/checkpoints/nine-source-git-transport-recovery/origin-cache-snapshot/reproduce_cache.js")+";return reproduceOriginCache;")();
const r=run(readText);process.stdout.write(JSON.stringify({status:r.status,passed:r.passed,failed:r.failed,qualification:r.qualification})+"\n");
