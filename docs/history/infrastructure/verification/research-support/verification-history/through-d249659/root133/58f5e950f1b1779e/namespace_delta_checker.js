function reviewNamespaceDelta(I,pinText){
 const checks=[];const test=(id,passed,details)=>checks.push({id,passed:!!passed,...(details===undefined?{}:{details})});
 const before="  let space := `Actual196TwoFourteenOuterLastRows",after="  let space := `Actual196TwoFourteenOuterAncestry";
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=I.original_source,selected=I.selected_source,op=JSON.parse(I.original_plan),sp=JSON.parse(I.selected_plan),record=JSON.parse(I.repair_record);
 test("original-source-fixed",pinText(old).git_blob==="9e69de15269192b01da035e2d2519d8915113699");
 test("selected-source-fixed",pinText(selected).git_blob==="79fb097583583c8e71c609b3b449381777c0ab67");
 test("old-line-exactly-once",old.split(before).length===2);
 test("new-line-exactly-once",selected.split(after).length===2);
 test("forward-whole-byte-equality",old.replace(before,after)===selected);
 test("inverse-whole-byte-equality",selected.replace(after,before)===old);
 test("source-length-unchanged",pinText(old).bytes===pinText(selected).bytes);
 test("supplier-module-literal",selected.includes("  let supplier := `P196.Actual196TwoFourteenOuterLastRows"));
 test("actual-donor-source-fixed",pinText(I.donor).git_blob==="27b8fa5d0090322b41e351a0d055b2afc634cd71");
 test("actual-donor-namespace",I.donor.includes("namespace Actual196TwoFourteenOuterAncestry\n"));
 test("actual-private-declaration",I.donor.includes("private theorem growing_plus_nine_balance"));
 test("official-private-name-constructor-literal",(selected.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===3);
 test("both-call-sites-literal",(selected.match(/accepted51514Last\[growing_plus_nine_balance\]/g)||[]).length===2);
 test("all-private-proof-bodies-literal",selected.slice(selected.indexOf("private theorem five_one_fifteen_fourteen_mode"))===old.slice(old.indexOf("private theorem five_one_fifteen_fourteen_mode")));
 test("public-types-body-proof-prints-literal",selected.slice(selected.indexOf("def FiveOneFifteenFourteenEarlierAt"))===old.slice(old.indexOf("def FiveOneFifteenFourteenEarlierAt")));
 test("full-audit-byte-equality",I.original_audit===I.selected_audit);
 test("full-audit-original-pin",pinText(I.selected_audit).git_blob==="8b99c2a6509ec5e90e345492c1be2435760c9395");
 test("original-plan-fixed",pinText(I.original_plan).git_blob==="5b51fb4839322a3b2e262cc2b33041d43dd8b93c");
 test("selected-plan-fixed",pinText(I.selected_plan).git_blob==="d55cb2712832e42401600679bab88b1a4e823ccb");
 for(const key of Object.keys(op).filter(x=>x!=="targets"))test("plan-original-field-literal:"+key,eq(op[key],sp[key]));
 test("only-two-additive-plan-fields",eq(Object.keys(sp).filter(k=>!Object.hasOwn(op,k)).sort(),["original_source_only_plan","source_namespace_repair"]));
 test("original-plan-additive-binding",["bytes","sha256","git_blob"].every(k=>sp.original_source_only_plan[k]===pinText(I.original_plan)[k]));
 test("one-target-remains",op.targets.length===1&&sp.targets.length===1);
 for(const key of Object.keys(op.targets[0]).filter(x=>x!=="source"))test("target-field-literal:"+key,eq(op.targets[0][key],sp.targets[0][key]));
 const oldSource=pinText(old),newSource=pinText(selected);
 for(const key of ["bytes","sha256","git_blob"])test("selected-source-target-binding:"+key,sp.targets[0].source[key]===newSource[key]);
 test("source-delta-record-exact-lines",record.delta.before===before&&record.delta.after===after&&record.delta.occurrences===1&&record.delta.byte_delta===0);
 test("source-delta-original-pin",["bytes","sha256","git_blob"].every(k=>record.original_source[k]===oldSource[k]));
 test("source-delta-selected-pin",["bytes","sha256","git_blob"].every(k=>record.selected_source[k]===newSource[k]));
 test("source-delta-audit-pin",["bytes","sha256","git_blob"].every(k=>record.unchanged_audit[k]===pinText(I.selected_audit)[k]));
 test("historical-namespace-finding-retained",I.original_review.counts.passed===1484&&I.original_review.counts.failed===1&&I.original_review.findings.length===1);
 test("sole-original-finding-resolved",I.original_review.findings[0].module==="P196.Actual196TwoFourteenOuterLastRows"&&selected.includes(after));
 test("no-native-or-replay-in-author-delta",record.native_actions===0&&record.accepted_proof_replays===0);
 const failures=checks.filter(x=>!x.passed);
 return {
  schema:"p196-51514-distinct-private-namespace-delta-review-v1",
  status:failures.length?"FINDING":"PASS_SOURCE_DELTA_NATIVE_PENDING",
  passed:checks.length-failures.length,failed:failures.length,checks,
  selected_source:newSource,unchanged_audit:pinText(I.selected_audit),selected_plan:pinText(I.selected_plan),
  original_whole_review:{git_blob:"e57c3f32aa8d06442e3d2a7ec575a81cae06260d",passed:1484,failed:1,status:"UNCHANGED_HISTORICAL_FINDING"},
  resolved_finding:"API-51514-LAST-PRIVATE-NAMESPACE",
  native_actions:0,accepted_proof_replays:0,candidate_edits:0
 };
}

if (typeof module !== 'undefined') module.exports = { reviewNamespaceDelta };
