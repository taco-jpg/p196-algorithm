const fs=require("fs"),path=require("path");
const root=process.argv[2],out=process.argv[3];
if(!root||!out)throw Error("usage: node AUTHOR_REPRODUCE.cjs PACKET OUTPUT_JSON");
const recipe=JSON.parse(fs.readFileSync(path.join(root,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8"));
const helpers=fs.readFileSync(path.join(root,recipe.hash_helpers),"utf8");
const H=new Function(helpers+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes,sha256bytes};")();
const files={};for(const r of recipe.inputs){const text=fs.readFileSync(path.join(root,r.file),"utf8"),p=H.fingerprint(text);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("input mismatch: "+r.file+" "+k);files[r.file]=text;}
const run=new Function(files[recipe.checker]+";return "+recipe.entrypoint+";")();
const report=run(files,H),text=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,text);if(report.failed)process.exitCode=1;
