const fs=require("fs"),path=require("path");
const root=process.argv[2]||__dirname;
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("CURRENT_DATA_INPUT_RECIPE.json"));
const H=new Function(read(recipe.hash_helpers))();
const files={};
for(const r of recipe.ordered_texts){const t=read(r.path),f=H.fingerprint(t);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(f[k]!==r[k])throw Error("Input binding "+r.path+" "+k);files[r.path]=t;}
const check=new Function(read(recipe.checker)+"\nreturn "+recipe.entrypoint+";")();
const report=check(files,H),body=JSON.stringify(report,null,2)+"\n";
if(body!==read("CURRENT_DATA_REPORT.json"))throw Error("Current report reproduction differs");
process.stdout.write(JSON.stringify({checks:report.checks,failed:report.failed,byte_exact:true})+"\n");
if(report.failed)process.exitCode=1;
