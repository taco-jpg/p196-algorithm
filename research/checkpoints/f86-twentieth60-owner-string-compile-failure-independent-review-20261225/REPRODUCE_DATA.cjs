/* Pure saved DATA reproduction only. No decoder, verifier, Lean, controller, provider or network call. */
const fs=require("fs"),path=require("path"),vm=require("vm");
const packet=path.resolve(process.argv[2]),out=path.resolve(process.argv[3]);
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipeText=read("DATA_INPUT_RECIPE.json"),recipe=JSON.parse(recipeText);
const H=vm.runInNewContext(read("HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})");
const files={"DATA_INPUT_RECIPE.json":recipeText};
for(const row of recipe.inputs){
  if(row.path.split("/").includes("..")||path.isAbsolute(row.path))throw Error("Invalid input path");
  const body=read("inputs/"+row.path),got=H.fingerprint(body);
  for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(got[k]!==row[k])throw Error("Input identity: "+row.path+" "+k);
  files[row.path]=body;
}
const check=vm.runInNewContext(read("INDEPENDENT_FAILURE_CHECKER.js")+"\nverifyOwnerStringCompileFailure");
const report=check(files,H),text=H.canon(report)+"\n";
if(text!==read("INDEPENDENT_FAILURE_CHECKS.json"))throw Error("Sealed report mismatch");
fs.writeFileSync(out,text);
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed})+"\n");
