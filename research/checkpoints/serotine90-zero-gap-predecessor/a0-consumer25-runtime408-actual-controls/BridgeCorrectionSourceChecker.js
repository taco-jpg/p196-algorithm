/* Focused source-only correction gate. Does not invoke an actual reader or decoder. */
function checkA0Consumer25OuterBridgeDecoderRoleSource(I,U){
"use strict";const checks=[];function need(v,name){checks.push({name,pass:!!v});if(!v)throw Object.assign(Error(name),{checks});}
function stable(v){if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";return JSON.stringify(v);}
const eq=(a,b,n)=>need(stable(a)===stable(b),n),pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
function whole(w,n){need(w&&typeof w.body==="string"&&w.record,n+" whole source");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),n);return w.body;}
const old={},now={};for(const key of ["reader","template","contract","recipe"]){old[key]=whole(I.before[key],"Before "+key);now[key]=whole(I.after[key],"After "+key);}
const native=whole(I.native_reader,"Closed native reader"),nativeTemplate=JSON.parse(whole(I.native_template,"Closed native NULL template"));
const generic=whole(I.generic_decoder,"Unchanged generic decoder"),separate=whole(I.binding_decoder,"Selected separate decoder");
const previous=JSON.parse(whole(I.previous_source_checks,"Saved source816 result")),inverse=JSON.parse(whole(I.inverse,"Complete narrow correction inverse"));
need(previous.status==="PASS_SOURCE_ONLY_A0_OUTER_NATIVE24_PLUS_TWO_CURRENT_ORIGINALS_UNBOUND"&&previous.check_count===816&&previous.checks.length===816&&previous.checks.every(c=>c.pass===true),"Previous source816 result authenticated without rerun");
eq(previous.selected.reader,I.before.reader.record,"816 selected complete before reader");
eq(previous.selected.template,I.before.template.record,"816 selected complete before template");
eq(previous.selected.binding_decoder,I.binding_decoder.record,"Separate decoder unchanged from816");
need(pin(I.native_reader.record).computed_git_blob==="ed100e12cf53718c7b5151908e71d0e11b0a5670"&&pin(I.native_template.record).computed_git_blob==="39030815c2f0326167fb04f3ed1077aee6ca42ef","Native reader and template remain literal");
need(pin(I.generic_decoder.record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&pin(I.binding_decoder.record).computed_git_blob==="60be28daa419249583fa65a3c8ff4eaa0f1a679e","Generic and separate decoder source identities unchanged");
const start=old.reader.indexOf("const bridge=nativeReady?{"),end=old.reader.indexOf("}:null;",start),beforeExpression="decoder_record:norm(I.native_decoder.record)",afterExpression="decoder_record:PROTOCOL.generic_decoder";
need(start>=0&&end>start,"Complete prior native bridge source span");
const fragment=old.reader.slice(start,end);need(fragment.split(beforeExpression).length===2,"Exactly one old generic result role within bridge");
const offset=start+fragment.indexOf(beforeExpression),expected=old.reader.slice(0,offset)+afterExpression+old.reader.slice(offset+beforeExpression.length);
need(now.reader===expected,"Only one bridge expression changes in entire reader");
const currentStart=now.reader.indexOf("const bridge=nativeReady?{"),currentEnd=now.reader.indexOf("}:null;",currentStart),bridge=now.reader.slice(currentStart,currentEnd);
need(bridge.includes(afterExpression)&&!bridge.includes(beforeExpression),"Native bridge uses generic source identity");
need(now.reader.slice(currentEnd).includes(beforeExpression),"Outer result retains saved generic result provenance");
need(native.includes('pin(e.decoder_record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"'),"Literal closed native source requirement");
const m=/^const PROTOCOL=(\{[^\n]*\});$/m.exec(now.reader);need(m!==null,"Complete literal protocol sources");
const protocol=JSON.parse(m[1]);eq(protocol.generic_decoder,I.generic_decoder.record,"Bridge generic source exactly fulfills native requirement");
eq(protocol.native_reader,I.native_reader.record,"Closed native reader selected");
eq(protocol.native_template,I.native_template.record,"Closed native template selected");
eq(protocol.binding_decoder,I.binding_decoder.record,"Separate decoder selected");
const oldT=JSON.parse(old.template),newT=JSON.parse(now.template);eq({...oldT,source_verifier:I.after.reader.record},newT,"Template only reader source pin changes");
const nulls=["runner_temp","os_defpath","terminal_run","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"];
for(const k of nulls)need(newT[k]===null,"Current original remains NULL "+k);
need(Object.values(newT.execution).every(v=>v===null),"Current reusable execution stays NULL");
for(const [k,v]of Object.entries(nativeTemplate.external_expected))need(v===null,"Unchanged native external NULL "+k);
need(Object.keys(nativeTemplate.external_expected).length===22&&nativeTemplate.raw_files===null,"Native22 external fields and absent originals unchanged");
const oldC=JSON.parse(old.contract),newC=JSON.parse(now.contract),expectedC=JSON.parse(old.contract);
expectedC.selected.reader=I.after.reader.record;expectedC.selected.template=I.after.template.record;expectedC.native_bridge.decoder_record=newC.native_bridge.decoder_record;
eq(expectedC,newC,"Contract only dependent pins and explicit decoder-role explanation change");
need(newC.native_bridge.decoder_record.includes("SOURCE record f0b23dd08e96aaad9b3dd705396340ac211bfee1")&&newC.native_bridge.decoder_record.includes("RESULT identity"),"Source and result provenance explicitly distinguished");
eq(newC.native_bridge.exact_fields,Object.keys(nativeTemplate.external_expected),"Unchanged exact22 native bridge names");
const oldR=JSON.parse(old.recipe),newR=JSON.parse(now.recipe),expectedR=JSON.parse(old.recipe);
expectedR.selected=newC.selected;expectedR.contract=I.after.contract.record;
expectedR.steps[6]+=" The bridge decoder_record is the unchanged generic decoder source record required by ed100e; preserve the saved decoder result identity separately in the outer result.";
eq(expectedR,newR,"Recipe only pins and exact bridge role clarification change");
need(newR.steps[2].includes("original_log.body")&&newR.steps[2].includes("log_record:original_log.record,require_both:false"),"Original complete text and LOG record recipe retained");
need(newR.steps[6].includes("Object.fromEntries(decoded.files.map(f => [f.member,{record:f.record,base64:f.base64}]))"),"Canonical native originals reused from saved generic result without decoder replay");
need(now.reader.includes('same(U.parseLosslessJSON(JSON.stringify(scope.limits)).value,U.parseLosslessJSON(JSON.stringify(spec.component.native_limits)).value,"Unchanged finite native process limits");'),"Earlier fixed-source fractional limits correction retained");
need(now.reader.includes("const original=(w,label)=>U.parseLosslessJSON(rawText(w,label)).value;"),"Genuine original lossless parsing unchanged");
need(now.reader.lastIndexOf("check_count:checks.length")>now.reader.lastIndexOf("norm("),"Check count remains after normalization checks");
let stages=0,positions=0;need(inverse.pair_count===4&&inverse.pairs.length===4,"Exact four dependent source pairs");
for(const p of inverse.pairs){
 let current=whole(inverse.pool[p.before_ref],p.role+" inverse before");
 eq(inverse.pool[p.before_ref],I.before[p.role],p.role+" before complete body matches focused input");
 for(const stage of p.stages){const before=current;for(const span of stage.spans.slice().sort((a,b)=>b.offset-a.offset)){need(current.slice(span.offset,span.offset+span.before.length)===span.before,p.role+" exact before span");current=current.slice(0,span.offset)+span.after+current.slice(span.offset+span.before.length);}
 need(current===whole(inverse.pool[stage.after_ref],p.role+" inverse after"),p.role+" complete forward body");
 let restored=current,shift=0;const reverse=stage.spans.slice().sort((a,b)=>a.offset-b.offset).map(s=>{const r={offset:s.offset+shift,before:s.after,after:s.before};shift+=s.after.length-s.before.length;return r;});
 for(const s of reverse.reverse()){need(restored.slice(s.offset,s.offset+s.before.length)===s.before,p.role+" exact reverse span");restored=restored.slice(0,s.offset)+s.after+restored.slice(s.offset+s.before.length);}
 need(restored===before,p.role+" whole reverse roundtrip");stages++;positions+=stage.spans.length;}
 eq(inverse.pool[p.after_ref],I.after[p.role],p.role+" final complete body matches focused input");
}
need(stages===4&&positions===4&&inverse.stage_count===stages&&inverse.position_count===positions,"Four exact stages and positions");
for(const [k,v]of Object.entries(I.operations))need(v===0,"No unauthorized operation "+k);
need(I.current_execution===null&&I.current_actual_result===null,"Focused source input remains current-unbound");
new Function(now.reader);need(true,"Final declaration syntax parses without invocation");
return {schema:"p196-a0-consumer25-outer-bridge-decoder-role-source-checks-v1",status:"PASS_SOURCE_ONLY_EXACT_GENERIC_DECODER_SOURCE_ROLE_CORRECTION",selected:Object.fromEntries(Object.entries(I.after).map(([k,w])=>[k,w.record])),binding_decoder:I.binding_decoder.record,native_reader:I.native_reader.record,native_template:I.native_template.record,generic_decoder:I.generic_decoder.record,prior_source_checks:I.previous_source_checks.record,prior816_reexecuted:false,inverse:I.inverse.record,current_execution:null,current_actual_result:null,actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,old_gate_invocations:0,checks,check_count:checks.length};
}
