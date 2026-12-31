"use strict";
const checks=[];
function check(name,ok){checks.push({name,pass:!!ok});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
check("input schema",I.schema==="P196_BOUNDED_P0_PREFIX_PRIOR_ART_INPUT_V1");
check("explicit repository",I.repository==="taco-jpg/p196-algorithm");
check("fixed indexed commit",I.indexed_ref==="20616aaaef99887c8d3f432e6efb1f6b9c88b7f6");
check("four requested original prefixes",eq(I.original_prefixes,[[16,12,9,8],[8,6,4,14],[4,3,2,7],[2,1,11,3]]));
check("two requested final families",eq(I.additional_families,["[10,9,5,6+9*r]","[11,9,1,2+9*r]"]));
check("seven actual text sources",Object.keys(I.sources).length===7);
for(const [sha,s] of Object.entries(I.sources)){
 check("complete source identity "+sha,eq(H.pin(s.body),s.pin)&&s.pin.git_blob===sha);
 check("immutable source location "+sha,s.ref===I.indexed_ref&&s.path.startsWith("research/checkpoints/")&&s.url==="https://github.com/taco-jpg/p196-algorithm/blob/"+s.ref+"/"+s.path);
 check("no inferred object or receipt "+sha,s.object===null&&s.receipt===null&&s.acceptance_verified_in_this_lookup===false);
}
check("five exact declaration headers",I.headers.length===5);
for(const h of I.headers){
 const s=I.sources[h.source],start=s.body.indexOf(h.marker),end=s.body.indexOf(" := by",start);
 check("header extraction "+h.name,start===h.offset&&start>=0&&end>start&&s.body.slice(start,end)===h.text);
 check("header identity "+h.name,eq(H.pin(h.text),h.pin));
 check("header location "+h.name,h.source_location.ref===s.ref&&h.source_location.path===s.path&&h.source_location.url===s.url);
}
const get=n=>I.headers.find(h=>h.name===n).text;
check("small-third guard preserved",get("five_family_two_one_small_growing_impossible").includes("(hv : v ≤ 8)")&&get("five_family_two_one_small_growing_impossible").includes("OverflowTail [1,v,w] s 11 1 1"));
check("second-eleven prefix preserved",get("actual_two_eleven_small_impossible").includes("[2,11,2*b,5+5*b]"));
check("second-eleven original clock and width",get("actual_two_eleven_small_impossible").includes("(ht : 2 ≤ t) (hL : 5 ≤ L)"));
const m=I.mode_definition,s=I.sources[m.source].body;
check("exact mode definition identity",eq(H.pin(m.text),m.pin)&&s.includes(m.text));
check("mode guard third 13/9/14",["[2,1,13,9+z]","[2,1,9,12+z]","[2,1,14,12+z]"].every(x=>m.text.includes(x))&&!m.text.includes("[2,1,11,"));
check("mode history preserves hypothesis",get("actual_two_one_mode_history").includes("(history : TwoOneTerminalCases b z (columnSum d L))"));
check("ten-nine-five match has leading six",get("actual_six_ten_nine_five_high_fifth_impossible").includes("[6,10,9,5]")&&get("actual_six_ten_nine_five_high_fifth_impossible").includes("(hL : 7 ≤ L)")&&get("actual_six_ten_nine_five_high_fifth_impossible").includes("11 ≤ columnSum d L 4"));
check("eleven-nine-one match has leading two",get("actual_two_eleven_nine_one_history").includes("[2,11,9,1]")&&get("actual_two_eleven_nine_one_history").includes("[1,5,9,10]"));
const seen=new Set();
for(const r of I.search_ledger){
 const id=r.tool+"::"+r.query;
 check("unique recorded query "+id,!seen.has(id));seen.add(id);
 check("recorded repository "+id,r.repository===I.repository);
 if(r.status==="fulfilled")check("bounded returned metadata count "+id,r.returned_count===r.results.length);
 else check("API error never used as empty search "+id,r.status==="API_ERROR_NO_ABSENCE_INFERENCE"&&!Object.prototype.hasOwnProperty.call(r,"returned_count")&&JSON.stringify(r.error_content).includes("429"));
}
const errors=I.search_ledger.filter(r=>r.status!=="fulfilled");
check("recorded rate limit retained",errors.length===1&&errors[0].query==='"2,1,11"');
for(const q of ['"wordPrefix" "10,9,5,6"','"wordPrefix" "10,9,5,15"','"wordPrefix" "11,9,1,2"','"wordPrefix" "11,9,1,11"']){
 const r=I.search_ledger.find(r=>r.tool==="search"&&r.query===q);
 check("actual empty bounded final query "+q,!!r&&r.status==="fulfilled"&&r.returned_count===0);
}
for(const k of ["receipt_acquisition","object_acquisition","native_execution","enumeration","proof_authorship","all_2500_comments_crawl"])check("scope "+k,I.scope[k]===false);
check("qualified absence scope",I.scope.absence_claim.includes("not a repository-wide absence proof"));
return {schema:"P196_BOUNDED_P0_PREFIX_PRIOR_ART_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_TEXT_CUSTODY_AND_SCOPE_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,search_observations:{records:I.search_ledger.length,successful:I.search_ledger.filter(x=>x.status==="fulfilled").length,api_errors:errors.length},conclusion:"No exact applicable contract located within the bounded recorded lookup. This is not a proof of global absence or of any candidate ancestry.",native_invocations:0,object_reads:0,enumeration_runs:0};
