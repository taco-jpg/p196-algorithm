const fs=require("node:fs");
const path=require("node:path");
const vm=require("node:vm");
const root=process.argv[2],out=process.argv[3];
if(!root||!out)throw Error("usage: node REPRODUCE_FAILURE_DATA.cjs REVIEW_ROOT OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("INPUT_RECIPE.json"));
const H=vm.runInNewContext(read(recipe.helper)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const input=JSON.parse(read(recipe.metadata));
input.files={};input.reference={};
for(const group of ["files","reference"])for(const r of recipe[group]){const s=read(r.file),p=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("input binding "+r.file+" "+k);input[group][r.key]=s;}
for(const k of ["current_control_text","active_pins_text"]){const r=recipe[k],s=read(r.file),p=H.fingerprint(s);for(const z of ["bytes","sha256","git_blob_sha1","mode"])if(p[z]!==r[z])throw Error("authority binding "+k);input[k]=s;}
const check=vm.runInNewContext(read(recipe.checker));
const report=check(input,H),text=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(out,text);
if(text!==read(recipe.expected_report)||report.failed!==0)throw Error("exact current report mismatch or failure");
console.log(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed}));
