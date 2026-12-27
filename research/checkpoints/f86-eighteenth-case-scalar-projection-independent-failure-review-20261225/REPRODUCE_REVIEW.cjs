"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const dir=path.resolve(process.argv[2]||"."),out=path.resolve(process.argv[3]||"REPRODUCED_FAILURE_DATA.json"),read=p=>fs.readFileSync(path.join(dir,p),"utf8");
const H=vm.runInNewContext(read("inputs/HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})",{});
const binding=JSON.parse(read("REVIEW_INPUT_BINDINGS.json")),files={};
for(const r of binding.rows){const text=read(r.review_path),pin=H.fingerprint(text);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(pin[k]!==r[k])throw Error("Input mismatch "+r.path+" "+k);files[r.path]=text;}
const verify=vm.runInNewContext(read("VERIFY_SCALAR_TIMEOUT_EVIDENCE.js")+"\nverifyCaseScalarTimeoutEvidence",{});
const report=verify(files,H),text=H.canon(report)+"\n";
if(text!==read("INDEPENDENT_DATA_CHECKS.json"))throw Error("Full current failure report mismatch");
fs.writeFileSync(out,text);process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed.length,decoder_executions:0,success_verifier_executions:0,native_acceptance:false})+"\n");
