function verifyPreparedN4TwoCorrectionSource(I,U){
 "use strict";
 const checks=[],ck=(name,value)=>{if(!value)throw Error(name);checks.push({name,status:"PASS"});};
 const id=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)),pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256}),eq=(a,b)=>U.equalLosslessValues(a,b);
 const inverse=JSON.parse(I.inverse.raw),before=I.original.raw,after=I.corrected.raw;
 for(const name of ["original","corrected","original_delta","original_review","inverse"])ck("complete byte identity "+name,eq(pin(id(I[name].raw)),pin(I[name].record)));
 ck("original b5e preserved",pin(I.original.record).git_blob==="b5e814f91714be60c11f39bb9a5d1103ff539dbf");
 ck("existing delta1ae7 preserved",pin(I.original_delta.record).git_blob==="1ae7c2cac7a49fddf752a217bacc5272afa1e452");
 ck("only one pair two spans",inverse.pairs.length===1&&eq(inverse.counts,{pairs:1,stages:2,positions:2}));
 const p=inverse.pairs[0];ck("whole before/after match",p.before===before&&p.after===after&&p.stages.length===2);
 let current=before,positions=0;
 for(const stage of p.stages){
  ck("stage before identity "+stage.label,eq(pin(id(current)),pin(stage.before_record)));
  ck("one unique positioned span "+stage.label,stage.positions.length===1);
  const q=stage.positions[0];positions++;
  ck("exact source offset "+stage.label,current.slice(q.before_offset_utf16,q.before_offset_utf16+q.before.length)===q.before&&current.split(q.before).length===2&&U.utf8Encode(current.slice(0,q.before_offset_utf16),U.LIMITS.logical_record_bytes).length===q.before_offset_bytes);
  current=current.slice(0,q.before_offset_utf16)+q.after+current.slice(q.before_offset_utf16+q.before.length);
  ck("stage after identity "+stage.label,eq(pin(id(current)),pin(stage.after_record))&&q.after_offset_utf16===q.before_offset_utf16&&U.utf8Encode(current.slice(0,q.after_offset_utf16),U.LIMITS.logical_record_bytes).length===q.after_offset_bytes);
 }
 ck("complete forward exact",current===after&&positions===2);
 for(const stage of [...p.stages].reverse()){
  const q=stage.positions[0];
  if(current.slice(q.after_offset_utf16,q.after_offset_utf16+q.after.length)!==q.after)throw Error("Inverse position differs");
  current=current.slice(0,q.after_offset_utf16)+q.before+current.slice(q.after_offset_utf16+q.after.length);
 }
 ck("complete inverse exact",current===before);
 const required='I.index.files.length===50&&new Set(I.index.files.map(f=>f.member)).size===50&&E(I.index.files.map(f=>f.member).sort(),I.expected.raw_members.slice().sort())';
 ck("exact first correction",after.includes(required)&&!before.includes(required));
 ck("bijection precedes per-entry identities",after.indexOf(required)<after.indexOf("for(const f of I.index.files)"));
 ck("exact second correction",before.split("pr.timeout_seconds<=60").length===2&&!after.includes("pr.timeout_seconds<=60")&&after.split("boundedNonnegative(pr.timeout_seconds,60)").length===2);
 const helper=raw=>raw.slice(raw.indexOf(" function boundedNonnegative("),raw.indexOf("\n const n4=",raw.indexOf(" function boundedNonnegative(")));
 ck("existing exact-decimal helper literal",helper(before)===helper(after)&&helper(after).includes("value&&value.source")&&helper(after).includes("BigInt"));
 ck("same public verifier entry",after.startsWith("function verifyN4SpatialRetryActual(I,U){"));
 ck("full50 gate remains full50",after.includes("Object.keys(I.original_raw).length===50")&&after.includes('a.current_stage_records.length===6')&&after.includes('a.status==="TWO_NEW_MODULES_TWO_FULL_ENDPOINTS16_ACCEPTED"'));
 ck("no partial-failure admission introduced",after.includes("attempt.failure===null")&&after.includes('r.status==="PASS"&&r.error===null')&&after.includes('pr.returncode===0'));
 ck("no source/helper/producer edit",I.producer_changes===0&&I.original_delta.raw===JSON.stringify(JSON.parse(I.original_delta.raw),null,2)+"\n");
 ck("actual332 reported14 excluded from gate use",I.actual332_root_report.classification==="FAILED_FIRST_N4_COMPILE_14_RAW_RECORDS"&&I.actual332_root_report.original_raw_included===false&&I.actual332_root_report.full50_verifier_applicable===false);
 ck("prepared verifier never executed",I.execution.prepared_verifier===0&&I.execution.fake_success_fixture===0&&I.execution.native===0&&I.execution.provider===0&&I.execution.refs===0);
 return{schema:"p196-native332-full50-verifier-correction-source-checks-v1",status:"PASS_TWO_CORRECTIONS_SOURCE_ONLY",checks:checks.length,results:checks,counts:inverse.counts,corrected_verifier:pin(I.corrected.record),prepared_verifier_executed:false,actual332_full50_applicable:false,qualification:"Pure source-byte/delta checks only. Actual332 is a reported partial failure and is not an input to this full-success verifier."};
}
