function checkRepair(original,repaired,audit,endpoint,H){
const oldBlock="private theorem predecessor_positive (a11 a12 l b p : Nat)\n    (ha11 : a11 = 2 ∨ a11 = 11) (ha12 : a12 ≤ 18)\n    (hl : l ≤ 1) (hb : b ≤ 1)",newBlock="private theorem predecessor_positive (a11 a12 l b p : Nat)\n    (ha11 : a11 = 2 ∨ a11 = 11) (ha12 : a12 ≤ 18)\n    (_hl : l ≤ 1) (hb : b ≤ 1)";const checks=[];const check=(id,passed)=>checks.push({id,passed:!!passed});
check("exact-one-original-helper",original.split(oldBlock).length===2);
check("exact-one-byte-underscore-insertion",repaired===original.replace(oldBlock,newBlock)&&H.fingerprint(repaired).bytes===H.fingerprint(original).bytes+1);
check("unchanged-original-44975-source",H.fingerprint(original).bytes===44975&&H.fingerprint(original).sha256==="9d1f4096e19c3becc482f2dc002f88d04072768d4b98e3b16f5b68c7dd4a1bd0");
check("unchanged-5893-full-literal-audit",H.fingerprint(audit).bytes===5893&&H.fingerprint(audit).sha256==="a9afaf20b088b68bc3b5fd28343c6acc64d53393559658206955b91319fdf3ac");
check("exact-original-public-source-type",original.includes(endpoint.literal_type)&&repaired.includes(endpoint.literal_type));
check("exact-original-expanded-audit-type",audit.includes(endpoint.audit_literal_type));
check("original17-14-five-retained",endpoint.original_binders===17&&endpoint.original_premises===14&&endpoint.conclusion_implications===5);
check("no-linter-or-warning-relaxation",!repaired.includes("linter.unusedVariables false")&&!repaired.includes("warningAsError false"));
check("no-proof-placeholder-or-axiom",!(/\\b(?:sorry|admit|axiom)\\b/).test(repaired)&&!(/\\b(?:sorry|admit|axiom)\\b/).test(audit));
const helper=repaired.slice(repaired.indexOf("private theorem predecessor_positive"),repaired.indexOf("private theorem next_lower_five"));check("renamed-unused-proof-hypothesis-not-referenced",helper.split("_hl").length===2&&!(/\\bhl\\b/).test(helper));
const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL":"PASS_UNCOMPILED_EXACT_PRIVATE_BINDER_REPAIR",check_count:checks.length,passed:checks.length-failed.length,failed,checks,native_processes:0,original_endpoint_acquisitions:0,P196:"UNDECIDED"};
}
