/* DATA-only wrapper. Never loads controller, codec, verifier or Lean. */
const fs=require("fs"),path=require("path");
const [packet,rowsFile,output]=process.argv.slice(2);if(!packet||!rowsFile||!output)throw Error("usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET CURRENT_GIT_ROWS.json REPORT.json");
const recipe=JSON.parse(fs.readFileSync(path.join(packet,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8"));
const files=Object.fromEntries(recipe.paths.map(p=>[p,fs.readFileSync(path.join(packet,p),"utf8")]));
const H=eval(files["AUTHOR_HASH_HELPERS.js"]+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const verify=eval(files["AUTHOR_DATA_CHECKER.js"]+"\nverifyFourteen62Gate");
const raw=JSON.parse(fs.readFileSync(rowsFile,"utf8")),rows=Array.isArray(raw)?raw:raw.complete_actual_leaf_bindings||raw.rows;
const report=verify({files,rows},H);fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");if(report.failed.length)process.exitCode=1;
