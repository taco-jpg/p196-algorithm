// Saved immutable DATA only. The original verifier is treated as text, never evaluated.
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const [reviewDir,inputDir,outFile]=process.argv.slice(2);
if(!reviewDir||!inputDir||!outFile)throw Error("usage: node REPRODUCE_SAVED_EVIDENCE.cjs REVIEW_DIR INPUT_DIR REPORT.json");
const read=p=>fs.readFileSync(p,"utf8"),recipe=JSON.parse(read(path.join(reviewDir,"INPUT_RECIPE.json")));
const hashSource=read(path.join(reviewDir,recipe.hash_helpers));
const H=vm.runInNewContext(hashSource+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const I={original_files:{},native_metadata:{},final_files:{},hash_helper_source:hashSource};
for(const row of recipe.ordered_inputs){
 const body=read(path.join(inputDir,row.input_file)),pin=H.fingerprint(body);
 for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(pin[k]!==row[k])throw Error("input identity "+row.input_file+" "+k);
 for(const d of row.destinations){if(d.group){I[d.group]??={};I[d.group][d.key]=body;}else I[d.key]=body;}
}
const objectSource=read(path.join(reviewDir,recipe.object_helpers)),metadataSource=read(path.join(reviewDir,recipe.metadata_helpers));
const objectFn=vm.runInNewContext(objectSource+"\nverifySavedPrivate38Object"),chunks={};
for(const row of recipe.saved_object_chunks)chunks[row.path]=read(path.join(inputDir,row.input_file));
I.object_report=objectFn(JSON.parse(I.object_carrier_text),chunks,H);
if(H.canon(I.object_report)+"\n"!==read(path.join(reviewDir,recipe.object_report)))throw Error("object report differs");
I.raw_projection=vm.runInNewContext(metadataSource+"\nprivate38ProjectionMetadataOnly")(I.original_log);
const git=JSON.parse(read(path.join(reviewDir,recipe.custody_git_evidence)));I.custody_raw=git.raw_commit;I.custody_tree=git.packet_tree;
const fn=vm.runInNewContext(objectSource+"\n"+read(path.join(reviewDir,recipe.checker))+"\nreviewPrivate38SavedSuccess");
const result=fn(I,H),serialized=H.canon(result)+"\n";
if(serialized!==read(path.join(reviewDir,recipe.report)))throw Error("independent report differs");
fs.writeFileSync(outFile,serialized);
if(result.failed.length)process.exitCode=1;
