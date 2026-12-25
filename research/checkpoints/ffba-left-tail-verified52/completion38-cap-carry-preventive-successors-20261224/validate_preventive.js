function validate(p,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),adopt=JSON.parse(p["current_adoption.json"]);
function apply(original,diff,rev){const input=original.split("\n"),dl=diff.split("\n"),out=[];let cur=0;for(let i=0;i<dl.length;i++){const m=dl[i].match(/^@@ -(\d+),(\d+) \+(\d+),(\d+) @@$/);if(!m)continue;const at=Number(rev?m[3]:m[1])-1;if(at<cur)throw Error("overlap");out.push(...input.slice(cur,at));cur=at;let used=0,emitted=0;while(i+1<dl.length&&!dl[i+1].startsWith("@@ ")){const ln=dl[++i];if(ln==="")continue;const tag=rev?(ln[0]==="+"?"-":ln[0]==="-"?"+":ln[0]):ln[0],body=ln.slice(1);if(tag===" "||tag==="-"){if(input[cur++]!==body)throw Error("context");used++;}if(tag===" "||tag==="+"){out.push(body);emitted++;}}if(used!==Number(rev?m[4]:m[2])||emitted!==Number(rev?m[2]:m[4]))throw Error("count");}out.push(...input.slice(cur));return out.join("\n");}
let nheaders=0,nsites=0,naudits=0;
for(const row of adopt.modules){const name=row.module.split(".").at(-1),before=p["history/"+name+"/source.before.lean"],after=p[row.path],delta=JSON.parse(p["deltas/"+name+".json"]),headers=JSON.parse(p["headers/"+name+".json"]);
ck(name+":original_hash",H.sha256(before)===row.original_sha256);ck(name+":current_hash",H.sha256(after)===row.source_sha256);ck(name+":current_size",H.utf8(after).length===row.utf8_bytes);
let f=before;for(const x of delta.changes){ck(name+":unique_before:"+x.site,f.split(x.before).length===2);f=f.replace(x.before,x.after);ck(name+":folded_scalar:"+x.site,/have hq : \(.+\)\/10=0 := by\n      simpa only \[(hr|h5r),Nat.reduceAdd,Nat.reduceDiv\]\n    simpa only \[List.reverse_cons,exit_append,exitCarry\] using hq/.test(x.after));}ck(name+":forward_exact",f===after);
let inv=after;for(const x of [...delta.changes].reverse()){ck(name+":unique_after:"+x.site,inv.split(x.after).length===2);inv=inv.replace(x.after,x.before);}ck(name+":inverse_exact",inv===before);
const bi=H.inspectLeanSource(before),ai=H.inspectLeanSource(after);ck(name+":imports_exact",JSON.stringify(bi.imports)===JSON.stringify(ai.imports));ck(name+":audits_exact",JSON.stringify(bi.audits)===JSON.stringify(ai.audits));
ck(name+":options_exact",JSON.stringify(before.match(/^set_option .+$/gm))===JSON.stringify(after.match(/^set_option .+$/gm)));
ck(name+":no_limit_growth",after.includes("set_option maxHeartbeats 4000000")&&after.includes("set_option maxRecDepth 10000"));
for(const[n,d]of Object.entries(bi.declarations))ck("header:"+n,d.header===ai.declarations[n]?.header&&headers.original[n]===d.header&&headers.current[n]===d.header);
ck(name+":diff_forward",apply(before,p["deltas/"+name+".diff"],false)===after);ck(name+":diff_inverse",apply(after,p["deltas/"+name+".diff"],true)===before);
ck(name+":no_own_failure_claim",delta.no_own_failure_claim===true);
nheaders+=Object.keys(ai.declarations).length;nsites+=delta.changes.length;naudits+=ai.audits.length;
}
ck("three_sources",adopt.modules.length===3);ck("seven_sites",nsites===7);ck("thirty_seven_headers",nheaders===37);ck("six_audits",naudits===6);
for(const row of adopt.current_import_resolution){const importer=adopt.modules.find(x=>x.module===row.module),target=adopt.modules.find(x=>x.module===row.import);ck("current_import:"+row.module,importer&&target&&H.inspectLeanSource(p[importer.path]).imports.includes(row.import)&&target.source_sha256===row.source_sha256&&target.git_blob_sha===row.git_blob_sha);}
const r=JSON.parse(p["evidence/observed_large_fourth_receipt.json"]);
ck("actual_other_source",r.source_sha256===H.sha256(p["evidence/observed_large_fourth_original_source.lean"])&&r.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenLargeFourth");
ck("actual_other_log",r.steps[0].log_sha256===H.sha256(p["evidence/observed_large_fourth_compile.log"]));
ck("actual_two_recursive_residuals",(p["evidence/observed_large_fourth_compile.log"].match(/error: unsolved goals/g)||[]).length===2);
ck("observed_failure_only_other_module",adopt.kind==="PREVENTIVE_ONLY_NO_OWN_NATIVE_FAILURE");
ck("d55_full_review_adopted",H.sha256(p["adopted_reviews/following_carry_root_review.json"])==="9325ad0b73c35538d67f4183cbb71371048f5ccb4865c463105306a8720de6ac");
ck("50a1_full_review_adopted",H.sha256(p["adopted_reviews/nine_exclusion_tail_review.json"])==="b2591cb30a10eb76fed3a76cac04759a63150b83714708d497b10bc1ab03ca82");
ck("all_old_bindings_retained",["nine_exclusion","following_carry","twelve_zero"].every(n=>typeof p["history/author_packet_bindings/"+n+".json"]==="string"));
ck("frozen38_unchanged",adopt.frozen_completion38==="UNCHANGED");ck("native_pending",adopt.native_status==="PENDING");ck("zero_execution",Object.values(adopt.execution).every(x=>x===0));
return{schema:"p196-preventive-carry-fold-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,checks,execution:adopt.execution,limitation:"Source/hash/header/inverse checks only. The three sources have no own native failure claim or native acceptance."};
}
