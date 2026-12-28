const fs=require("fs"),crypto=require("crypto"),path=require("path");
const root=__dirname,files=JSON.parse(fs.readFileSync(path.join(root,"CORRECTED_AUDIT_INPUTS.json"),"utf8"));
const H=new Function(files["AUTHOR_HASH_HELPERS.js"]+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes,sha256bytes};")();
const verify=new Function(files["AUTHOR_DATA_CHECKER.js"]+";return verifySeventeenSurvivingSource;")();
const report=verify(files,H),raw=JSON.stringify(report,null,2)+"\n",expected=files["AUTHOR_DATA_REPORT.json"];
fs.writeFileSync(path.join(root,"CURRENT93_REPRODUCED.json"),raw,{flag:"wx"});
const binding={schema:1,check_count:report.check_count,failed:report.failed,byte_exact:raw===expected,sha256:crypto.createHash("sha256").update(raw).digest("hex"),current_author_executions:1,historical233_repeats:0,source_or_native_executions:0};
fs.writeFileSync(path.join(root,"CURRENT93_REPRODUCTION_BINDING.json"),JSON.stringify(binding,null,2)+"\n",{flag:"wx"});
console.log(JSON.stringify(binding));if(!binding.byte_exact||binding.failed)process.exitCode=1;
