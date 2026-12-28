"use strict";
function reproduce(files) {
 const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H;
 const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]);let raw="";
 for(const p of manifest.parts){const text=files[p.name];const h=H(text);if(["bytes","sha256","git_blob"].some(k=>h[k]!==p[k]))throw Error("Part identity "+p.name);const x=JSON.parse(text);if(x.index!==manifest.parts.indexOf(p)+1||x.count!==manifest.parts.length)throw Error("Part order");raw+=x.fragment;}
 const h=H(raw);if(["bytes","sha256","git_blob"].some(k=>h[k]!==manifest.reconstructed[k]))throw Error("Reconstructed input identity");
 const cm={exports:{}};new Function("module",files["check_current.cjs"])(cm);const result=cm.exports.checkCurrent(JSON.parse(raw),H);
 const stored=JSON.parse(files["CURRENT_CHECKS.json"]);if(JSON.stringify(result)!==JSON.stringify(stored))throw Error("Current check result mismatch");
 const report=JSON.parse(files["CONTROL_REVIEW.json"]);if(report.checks_passed!==result.passed||report.checks_failed!==0||result.failed!==0)throw Error("Report count");
 return {status:"RETURNED_CURRENT_CHECKS_REPRODUCED",passed:result.passed,failed:result.failed,input:h,parts:manifest.parts.length};
}
module.exports={reproduce};
