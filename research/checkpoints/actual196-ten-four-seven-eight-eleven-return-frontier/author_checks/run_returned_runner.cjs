const fs = require("node:fs");
const path = require("node:path");
const {pathToFileURL} = require("node:url");
(async () => {
  const read = p => fs.readFileSync(path.join(__dirname,p),"utf8");
  const manifest = JSON.parse(read("INPUTS.json"));
  const files = {};
  for (const p of ["INPUTS.json","hash_runtime.cjs","check_source.cjs",...manifest.parts.map(x=>x.path)]) files[p]=read(p);
  const {reproduce} = await import(pathToFileURL(path.join(__dirname,"reproduce.mjs")).href);
  const result = reproduce(files);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  if (result.failed) process.exitCode=1;
})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
