"use strict";
const fs=require("fs"),path=require("path");
const current=path.resolve(process.argv[2]),early=path.resolve(process.argv[3]),side=path.resolve(process.argv[4]),out=path.resolve(process.argv[5]);
const read=(root,p)=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read(side,"PUBLICATION_DATA_INPUT_RECIPE.json")),rb=JSON.parse(read(side,"SOURCE_READBACK.json")),ev=JSON.parse(read(side,"ACTUAL_GIT_EVIDENCE.json"));
const H=new Function(read(current,recipe.helper.candidate_file)+"\nreturn {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
function loadRows(root,rows){const result={};for(const r of rows){const t=read(root,r.path),p=H.fingerprint(t);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Input mismatch: "+r.path+" "+k);result[r.path]=t;}return result;}
const files=loadRows(current,recipe.current_candidate.rows),early_files=loadRows(early,recipe.early_baseline.rows);
const verify=new Function(read(side,recipe.checker)+"\nreturn verifyQ17EightPublication;")();
const result=verify({files,early_files,expected_rows:rb.expected_rows,actual_packet:ev.actual_packet,raw_commit:ev.raw_commit,compare:ev.compare,spine:ev.spine,fresh_reads:rb.fresh_reads},H),text=H.canon(result)+"\n";
fs.writeFileSync(out,text);if(text!==read(side,recipe.report))throw Error("Sealed publication report differs");if(result.failed.length)process.exitCode=1;
console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed.length}));
