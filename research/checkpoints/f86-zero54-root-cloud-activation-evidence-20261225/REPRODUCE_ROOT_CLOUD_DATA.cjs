"use strict";
const fs=require("fs"),path=require("path"),read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const H=new Function(read("DATA_HASH_HELPERS.js")+";return {fp:fingerprint,sha1:sha1bytes,utf8};")();
const recipe=JSON.parse(read("ROOT_CLOUD_DATA_INPUT_RECIPE.json")),input=JSON.parse(read("ROOT_CLOUD_FINALIZATION_DATA_INPUTS.json"));
function materialize(base,rows){return Object.fromEntries(rows.map(row=>{const value=fs.readFileSync(path.join(base,row.path),"utf8"),actual=H.fp(value);if(Object.keys(actual).some(k=>actual[k]!==row[k]))throw Error("Input identity "+row.path);return [row.path,value];}));}
input.texts=materialize(process.argv[2],recipe.current_texts);input.reviewTexts=materialize(process.argv[3],recipe.review_texts);
const report=new Function("H",read("ROOT_CLOUD_FINALIZATION_CHECKER.js")+";return x=>verifyZero54CloudFinalizationData(x,H);")(H)(input),body=JSON.stringify(report,null,2)+"\n";
if(body!==read("ROOT_CLOUD_FINALIZATION_DATA_REPORT.json"))throw Error("Whole report reproduction differs");
fs.writeFileSync(process.argv[4],body);console.log(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed,byte_exact:true}));process.exit(report.failed.length?1:0);

