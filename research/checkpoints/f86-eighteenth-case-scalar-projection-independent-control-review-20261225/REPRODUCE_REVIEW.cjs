"use strict";
const fs=require("fs"),path=require("path");
const packet=path.resolve(process.argv[2]||"."),out=process.argv[3],review=__dirname;
const R=p=>fs.readFileSync(path.join(review,p),"utf8"),P=p=>fs.readFileSync(path.join(packet,p),"utf8");
const H=new Function(R("DATA_HASH_HELPERS.js")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};")();
const binding=JSON.parse(R("REVIEW_INPUT_BINDINGS.json")),files={};
for(const p of binding.paths)files[p]=P(p);
for(const b of binding.bindings){const a=H.fingerprint(files[b.path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(a[k]!==b[k])throw Error("Whole input mismatch "+b.path);}
const recipe=JSON.parse(files["SCALAR_DATA_INPUT_RECIPE.json"]),af={"SCALAR_DATA_INPUT_RECIPE.json":files["SCALAR_DATA_INPUT_RECIPE.json"]};for(const p of recipe.paths)af[p]=files[p];
const rows=JSON.parse(R("ACTUAL_ROWS.json")),author=new Function(files[recipe.checker]+";return "+recipe.entrypoint+";")()(af,rows,H),authorText=JSON.stringify(author,null,2)+"\n";
if(author.failed!==0||authorText!==files["SCALAR_DATA_CHECKS.json"]||authorText!==R("AUTHOR_REPRODUCED_DATA.json"))throw Error("Current author report differs");
const input={files,rows,git:JSON.parse(R("ACTUAL_GIT_INPUTS.json")),baseline_rows:JSON.parse(R("BASELINE_ACTUAL_ROWS.json")),author_report_text:authorText,author_readback:JSON.parse(R("AUTHOR_PUBLICATION_READBACK.json"))};
const report=new Function(R("INDEPENDENT_DATA_CHECKER.js")+";return verifyScalarProjectionControls;")()(input,H),text=JSON.stringify(report,null,2)+"\n";
if(report.failed!==0||text!==R("INDEPENDENT_DATA_CHECKS.json"))throw Error("Independent report differs");
const schema=new Function(R("VERIFY_FINAL_REVIEW_SCHEMA.js")+";return verifyScalarControlReviewSchema;")()(JSON.parse(R("INDEPENDENT_CONTROL_REVIEW.json")),files,report,H);
if(schema.failed!==0||JSON.stringify(schema,null,2)+"\n"!==R("REVIEW_SCHEMA_CHECKS.json"))throw Error("Review schema differs");
if(out)fs.writeFileSync(out,text);else process.stdout.write(text);
