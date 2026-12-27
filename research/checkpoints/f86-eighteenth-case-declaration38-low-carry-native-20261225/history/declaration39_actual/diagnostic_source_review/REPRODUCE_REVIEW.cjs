const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const root=process.argv[2],out=process.argv[3];if(!root||!out)throw Error("usage: node REPRODUCE_REVIEW.cjs REVIEW_ROOT OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("REVIEW_INPUT_RECIPE.json"));
const H=vm.runInNewContext(read(recipe.helper)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const input=JSON.parse(read(recipe.metadata));input.files={};
for(const r of recipe.current_files){const s=read(r.file),p=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("current binding "+r.file);input.files[r.key]=s;}
for(const r of recipe.string_inputs){const s=read(r.file),p=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("authority binding "+r.file);input[r.key]=s;}
const ar=JSON.parse(input.files["AUTHOR_DATA_INPUT_RECIPE.json"]),af=Object.fromEntries(ar.rows.map(r=>[r.path,input.files[r.path]]));af["AUTHOR_DATA_INPUT_RECIPE.json"]=input.files["AUTHOR_DATA_INPUT_RECIPE.json"];
const AH=vm.runInNewContext(af["AUTHOR_HASH_HELPERS.js"]+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})"),av=vm.runInNewContext(af["AUTHOR_DATA_CHECKER.js"]+"\nverifyCase39Repair;"),author=AH.canon(av(af,AH))+"\n";if(author!==read(recipe.expected_author))throw Error("current author report mismatch");
input.author_reproduced=author;const verify=vm.runInNewContext(read(recipe.checker)),report=verify(input,H),text=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,text);if(report.failed||text!==read(recipe.expected_independent))throw Error("current independent report mismatch or failure");console.log(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed,author_checks:516}));
