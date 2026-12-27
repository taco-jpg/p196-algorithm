const fs=require("fs"),path=require("path");
const [candidateDir,reviewDir,out]=process.argv.slice(2);
if(!candidateDir||!reviewDir||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs CANDIDATE_DIR REVIEW_DIR OUTPUT_JSON");
const read=(dir,p)=>fs.readFileSync(path.join(dir,p),"utf8");
const recipe=JSON.parse(read(reviewDir,"CURRENT_INPUT_RECIPE.json"));
const files={};for(const row of recipe.rows)files[row.path]=read(candidateDir,row.path);
const H=new Function(read(reviewDir,"DATA_HASH_HELPERS.js")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
for(const row of recipe.rows){const a=H.fingerprint(files[row.path]);if(!["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===row[k]))throw Error("Whole input mismatch: "+row.path);}
const author=new Function(files["AUTHOR_DATA_CHECKER.js"]+";return verifyQ17ThirteenEightPacket;")();
const authorFiles={};const ar=JSON.parse(files["AUTHOR_DATA_INPUT_RECIPE.json"]);for(const row of ar.rows)authorFiles[row.path]=files[row.path];authorFiles["AUTHOR_DATA_INPUT_RECIPE.json"]=files["AUTHOR_DATA_INPUT_RECIPE.json"];
const authorText=H.canon(author(authorFiles,H))+"\n";
if(authorText!==files["AUTHOR_DATA_CHECKS.json"])throw Error("Current author report differs");
const verify=new Function(read(reviewDir,"INDEPENDENT_DATA_CHECKER.js")+";return verifyQ20EightIndependent;")();
const report=verify({files,rows:JSON.parse(read(reviewDir,"ACTUAL_CANDIDATE_BINDINGS.json")).rows,raw_commit:JSON.parse(read(reviewDir,"RAW_CANDIDATE_COMMIT.json")),raw_tree:JSON.parse(read(reviewDir,"RAW_CANDIDATE_TREE.json")),author_reproduced_text:authorText,later_parent:{...JSON.parse(read(reviewDir,"LATER_PARENT_AUTHORITY.json")),files:Object.fromEntries(["INDEPENDENT_SOURCE_REVIEW.json","INDEPENDENT_BINDINGS.json","SOURCE_READBACK.json"].map(p=>[p,read(reviewDir,"later_parent/"+p)]))}},H);
fs.writeFileSync(out,JSON.stringify(report,null,2)+"\n");
if(report.failed.length||report.pending.length)process.exitCode=1;
