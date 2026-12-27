// Pure DATA only. Supply saved immutable inputs; no network, decoder or native invocation.
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const [reviewDir,inputDir,reportFile]=process.argv.slice(2);
if(!reviewDir||!inputDir||!reportFile)throw Error("usage: node REPRODUCE_CONTEXT_DATA.cjs REVIEW_DIR INPUT_DIR REPORT.json");
const read=p=>fs.readFileSync(p,"utf8");
const recipe=JSON.parse(read(path.join(reviewDir,"INPUT_RECIPE.json")));
const H=vm.runInNewContext(read(path.join(reviewDir,recipe.hash_helpers))+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const I={gate_files:{},current_context_root:recipe.derived_inputs.current_context_root,git:JSON.parse(read(path.join(reviewDir,recipe.git_evidence)))};
for(const row of recipe.ordered_inputs){
 const body=read(path.join(inputDir,row.input_file)),pin=H.fingerprint(body);
 for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(pin[k]!==row[k])throw Error("input identity "+row.input_file+" "+k);
 if(row.group==="gate_files")I.gate_files[row.key]=body;else I[row.key]=body;
}
I.ledger=JSON.parse(I.ledger_text);I.closed_ledger=JSON.parse(I.closed_ledger_text);
const verify=vm.runInNewContext(read(path.join(reviewDir,recipe.checker))+"\nverifyPrivate38CurrentContext");
const result=verify(I,H),text=H.canon(result)+"\n";
if(text!==read(path.join(reviewDir,recipe.report)))throw Error("report bytes differ");
fs.writeFileSync(reportFile,text);
if(result.failed.length)process.exitCode=1;
