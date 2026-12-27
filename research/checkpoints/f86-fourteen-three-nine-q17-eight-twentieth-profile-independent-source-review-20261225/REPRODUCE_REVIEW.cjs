"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const dir=path.resolve(process.argv[2]||"."),out=path.resolve(process.argv[3]||"REPRODUCED_INDEPENDENT_SOURCE_DATA.json");
const read=p=>fs.readFileSync(path.join(dir,p),"utf8"),json=p=>JSON.parse(read(p));
const H=vm.runInNewContext(read("DATA_HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})",{});
const bindings=json("INDEPENDENT_BINDINGS.json"),files={},side={};
for(const r of bindings.selected_whole_input_rows){const s=read(r.review_path),p=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Input identity "+r.path+" "+k);files[r.path]=s;}
for(const r of bindings.author_sidecar.rows){const s=read(r.review_path),p=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw Error("Sidecar identity "+r.path+" "+k);side[r.path]=s;}
const recipe=JSON.parse(files["AUTHOR_DATA_INPUT_RECIPE.json"]),authorFiles={};
for(const r of recipe.rows){const p=r.path||r.file;authorFiles[p]=files[p];}
authorFiles["AUTHOR_DATA_INPUT_RECIPE.json"]=files["AUTHOR_DATA_INPUT_RECIPE.json"];
const authorFn=vm.runInNewContext(files["AUTHOR_DATA_CHECKER.js"]+"\nverifyQ17EightTwentiethProfilePacket",{});
const author=authorFn(authorFiles,H),authorText=H.canon(author)+"\n";
if(authorText!==files["AUTHOR_DATA_CHECKS.json"])throw Error("Current author report differs");
const reproduce={entrypoint:"verifyQ17EightTwentiethProfilePacket(files,H)",check_count:author.check_count,failed:author.failed,whole_report_exact:true,identity:H.fingerprint(authorText),execution:"Only current pure structural DATA checker; no Lean, project helper, model, controller, native or original endpoint."};
const fn=vm.runInNewContext(read("INDEPENDENT_SOURCE_CHECKER.js")+"\nverifyQ17ProfileSource",{});
const report=fn({files,git:json("ACTUAL_GIT_EVIDENCE.json"),bindings:bindings.selected_whole_input_rows,side,author_reproduction:reproduce,reviewer:"/root/audit_existing"},H),text=H.canon(report)+"\n";
if(text!==read("INDEPENDENT_SOURCE_DATA.json"))throw Error("Independent report differs");
const schemaFn=vm.runInNewContext(read("REVIEW_SCHEMA_CHECKER.js")+"\nverifyQ17ProfileReviewSchema",{});
const schema=schemaFn(json("INDEPENDENT_SOURCE_REVIEW.json"),report,JSON.parse(files["EXACT_ENDPOINT_CONTRACT.json"]));
if(H.canon(schema)+"\n"!==read("REVIEW_SCHEMA_CHECKS.json"))throw Error("Review schema report differs");
fs.writeFileSync(out,text);
process.stdout.write(JSON.stringify({status:report.status,independent:report.check_count,author:author.check_count,schema:schema.check_count,failed:report.failed.length+schema.failed.length,output:out})+"\n");
