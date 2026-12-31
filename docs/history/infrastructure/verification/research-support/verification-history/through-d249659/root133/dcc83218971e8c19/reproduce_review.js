"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const {runReview}=require("./review_checker.js");
const {reviewNamespaceDelta}=require("./namespace_delta_checker.js");
const root=path.resolve(process.argv[2]||".");
const M=JSON.parse(fs.readFileSync(path.join(root,"inputs_manifest.json"),"utf8"));
const hash=(algorithm,b)=>crypto.createHash(algorithm).update(b).digest("hex");
function pinText(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:hash("sha256",b),git_blob:hash("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))};}
function read(r){const s=fs.readFileSync(path.join(root,r.relative_path),"utf8"),p=pinText(s);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==r[k])throw Error(r.relative_path+" "+k+" differs");return s;}
const I={files:{},source_packet:JSON.parse(read(M.original_packet))},selected={};
for(const r of M.original_files)I.files[r.input_name]=read(r);
for(const r of M.selected_files)selected[r.input_name]=read(r);
read(M.repair_packet);
for(const r of M.references)I[r.role==="accepted_source_snapshot"?"snapshot":r.role]=JSON.parse(read(r));
const original=runReview(I,pinText);
const delta=reviewNamespaceDelta({
 original_source:I.files["BFiveOneFifteenFourteenReturn.lean"],
 selected_source:selected["BFiveOneFifteenFourteenReturn.lean"],
 original_audit:I.files["BFiveOneFifteenFourteenReturn.full1.audit.lean"],
 selected_audit:selected["BFiveOneFifteenFourteenReturn.full1.audit.lean"],
 original_plan:I.files["dependency_plan.json"],selected_plan:selected["dependency_plan.json"],
 repair_record:selected["repair.json"],
 donor:I.snapshot.provider_sources["P196.Actual196TwoFourteenOuterLastRows"],
 original_review:original
},pinText);
const expectedOriginal=original.counts.failed===1&&original.checks.filter(x=>!x.passed)[0].id==="private-macro-namespace:accepted51514Last[";
const status=expectedOriginal&&delta.failed===0?"PASS_SOURCE_ONLY_UNCOMPILED":"FINDING";
process.stdout.write(JSON.stringify({status,original,delta,native_actions:0},null,2)+"\n");
process.exitCode=status==="PASS_SOURCE_ONLY_UNCOMPILED"?0:1;
