"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const dir=__dirname, integritySource=fs.readFileSync(path.join(dir,"integrity.js"),"utf8"), baselineSource=fs.readFileSync(path.join(dir,"baseline.js"),"utf8"), currentSource=fs.readFileSync(path.join(dir,"parser.js"),"utf8");
function nativePin(bytes){if(typeof bytes==="string")bytes=Buffer.from(bytes,"utf8");return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0")).update(bytes).digest("hex"),bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex")};}
assert.equal(nativePin(baselineSource).git_blob,"df0696cb8a232d73ffdd2d68eb051153b4794aec");
assert.equal(nativePin(currentSource).git_blob,"2a824f72c29d412e07a56c20080d13ab2138accc");
assert.equal(nativePin(integritySource).git_blob,"766908e8d01b71b568aeb40d0ae83825408c7649");
const H=new Function("return ("+integritySource+")()")();
const current=new Function("return ("+currentSource+")")()(H),baseline=new Function("return ("+baselineSource+")")()(H);
const manifest={schema:"p196-five-roots-next-column-original-import-restoration-v1",subjects:Array.from({length:195},(_,n)=>({invocation_order:n,module:"Synthetic.Module"+n}))};
const prefix=current.protocols.native195.prefix;
function copy(value){return JSON.parse(JSON.stringify(value));}
function records(bytes,module="Synthetic.Module0",kind="stdout"){
 if(typeof bytes==="string")bytes=Buffer.from(bytes);
 const count=Math.max(1,Math.ceil(bytes.length/262144)),header={schema:current.protocols.native195.schema,kind,module,whole:nativePin(bytes),parts:count,part_byte_limit:262144};
 const out=[{type:"BEGIN",value:header}],pins=[];
 for(let n=0;n<count;n++){const chunk=bytes.subarray(n*262144,(n+1)*262144),pin={index:n,...nativePin(chunk)};pins.push(pin);out.push({type:"PART",value:{...header,part:pin,content_base64:chunk.toString("base64")}});}
 out.push({type:"END",value:{...header,status:"EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",part_pins:pins,log_emitted:true}});return out;
}
function logOf(rows){return rows.map(row=>"2026-01-01T00:00:00.000Z "+prefix+"_"+(row.type==="RESULT"?"SOURCE_RESULT_BASE64=":"RETAINED_"+row.type+"_BASE64=")+Buffer.from(JSON.stringify(row.value)).toString("base64")).join("\n")+"\n";}
function parse(rows,m=manifest){const log=logOf(rows),index=current.scan(log,"native195");return{log,index,result:current.partialGroups(log,index,m)};}
const cases=[];
function test(name,fn){try{fn();cases.push({name,status:"PASS"});}catch(error){cases.push({name,status:"FAIL",error:String(error.stack||error)});}}
test("complete_prefix_and_one_unmaterialized_trailing_group",()=>{
 const rows=records("first\n").concat(records("","Synthetic.Module0","stderr"),records('{"synthetic":true}',"Synthetic.Module0","original_object_envelope"),records(Buffer.alloc(262145,65),"Synthetic.Module1").slice(0,2));
 const p=parse(rows),r=p.result;assert.equal(r.groups.length,3);assert.equal(r.trailing_group.observed_part_markers,1);assert.equal(r.trailing_group.expected_parts,2);assert.equal(r.trailing_group.whole_materialized,false);assert.equal(r.trailing_group.declared_identity_verified,false);assert.equal(r.trailing_group.proof_or_object_acceptance,false);assert.equal(r.original_final_result_present,false);assert.equal(r.proof_or_object_acceptance,false);
 for(const group of r.groups){const out=current.materialize(p.log,group);assert.deepEqual(nativePin(Buffer.from(out.bytes)),group.header.whole);}
});
test("complete_only_and_empty_partial_logs_claim_no_acceptance",()=>{
 const p=parse(records("ok"));assert.equal(p.result.groups.length,1);assert.equal(p.result.trailing_group,null);assert.equal(p.result.proof_or_object_acceptance,false);
 const log="ordinary retained text\n",index=current.scan(log,"native195"),empty=current.partialGroups(log,index,manifest);assert.equal(empty.groups.length,0);assert.equal(empty.trailing_group,null);
});
test("baseline_whole_inverse_and_final_result_contract_remain_exact",()=>{
 const start=currentSource.indexOf("  function partialGroups("),end=currentSource.indexOf("  return {protocols, scan, finalResult, groups, materialize, stable, pinEqual, partialGroups};",start);assert.ok(start>=0&&end>start);
 const restored=(currentSource.slice(0,start)+currentSource.slice(end)).replace("  return {protocols, scan, finalResult, groups, materialize, stable, pinEqual, partialGroups};","  return {protocols, scan, finalResult, groups, materialize, stable, pinEqual};");assert.equal(restored,baselineSource);
 const log=logOf(records("ok")),index=current.scan(log,"native195");assert.throws(()=>baseline.finalResult(log,index),/exactly one complete final result/);assert.throws(()=>current.finalResult(log,index),/exactly one complete final result/);assert.throws(()=>current.groups(log,index,null),/final subject records/);
});
test("final_marker_other_protocol_and_forged_index_are_rejected",()=>{
 assert.throws(()=>parse(records("ok").concat([{type:"RESULT",value:{subjects:[]}}])),/absent final result/);
 const p=parse(records("ok")),bad=copy(p.index);bad.markers.pop();assert.throws(()=>current.partialGroups(p.log,bad,manifest),/exact original marker index/);assert.throws(()=>current.partialGroups(p.log,{...p.index,family:"std2"},manifest),/native195 only/);
});
test("unknown_duplicate_and_nonmonotone_groups_are_rejected",()=>{
 assert.throws(()=>parse(records("x","Synthetic.Unlisted")),/known native195/);assert.throws(()=>parse(records("x").concat(records("x"))),/unique partial retained group/);assert.throws(()=>parse(records("x","Synthetic.Module1").concat(records("x"))),/emission order/);assert.throws(()=>parse(records("","Synthetic.Module0","stderr").concat(records("x"))),/emission order/);
});
test("manifest_order_and_header_bounds_are_enforced",()=>{
 const short=copy(manifest);short.subjects.pop();assert.throws(()=>parse(records("x"),short),/subject count/);
 const dup=copy(manifest);dup.subjects[1].module=dup.subjects[0].module;assert.throws(()=>parse(records("x"),dup),/unique manifest/);
 const order=copy(manifest);order.subjects[1].invocation_order=2;assert.throws(()=>parse(records("x"),order),/manifest subject order/);
 for(const mutate of[h=>{h.extra=true;},h=>{h.whole.extra=true;},h=>{h.part_byte_limit=1;},h=>{h.whole.bytes=2*1024*1024+1;},h=>{h.parts=2;},h=>{h.schema="wrong";},h=>{h.kind="execution";}]){const rows=records("x");mutate(rows[0].value);assert.throws(()=>parse(rows));}
});
test("complete_end_status_projection_and_all_part_pins_are_checked",()=>{
 for(const mutate of[e=>{e.extra=true;},e=>{e.log_emitted=false;},e=>{e.status="PASS";},e=>{e.module="Synthetic.Module1";},e=>{e.part_pins=[];},e=>{e.part_pins[0].index=1;},e=>{e.part_pins[0].bytes=9;},e=>{e.part_pins[0].sha256="x";}]){const rows=records("x");mutate(rows[rows.length-1].value);assert.throws(()=>parse(rows));}
});
test("unchanged_materializer_rejects_content_and_part_order_corruption",()=>{
 const bad=records("x");bad[1].value.content_base64=Buffer.from("y").toString("base64");const p=parse(bad);assert.throws(()=>current.materialize(p.log,p.result.groups[0]),/complete byte pin mismatch/);
 const swapped=records(Buffer.alloc(262145,66));[swapped[1],swapped[2]]=[swapped[2],swapped[1]];const q=parse(swapped);assert.throws(()=>current.materialize(q.log,q.result.groups[0]),/original ordered part pin/);
});
test("incomplete_middle_is_rejected_and_trailing_metadata_stays_unadopted",()=>{
 const incomplete=records(Buffer.alloc(262145,67)).slice(0,2);assert.throws(()=>parse(incomplete.concat(records("later","Synthetic.Module1"))),/ordered part markers/);
 const noEnd=records("x").slice(0,2);assert.throws(()=>parse(noEnd.concat(records("later","Synthetic.Module1"))),/end marker/);
 const tail=parse(noEnd).result;assert.equal(tail.groups.length,0);assert.equal(tail.trailing_group.expected_parts,1);assert.equal(tail.trailing_group.whole_materialized,false);
 const header=parse(records("x").slice(0,1)).result;assert.equal(header.trailing_group.observed_part_markers,0);
});
const report={schema:"p196-native195-partial-group-parser-synthetic-cases-v1",status:cases.every(x=>x.status==="PASS")?"PASS":"FAIL",required:9,executed:cases.length,passed:cases.filter(x=>x.status==="PASS").length,failed:cases.filter(x=>x.status==="FAIL").length,cases,baseline:nativePin(baselineSource),parser:nativePin(currentSource),integrity:nativePin(integritySource),fixture:nativePin(fs.readFileSync(__filename)),original_log_reads:0,original_acquisition_requests:0,source_or_Lean_invocations:0,data:"INVENTED_SYNTHETIC_RECORDS_ONLY"};
assert.equal(cases.length,9);const at=process.argv.indexOf("--report");assert.ok(at>=0&&process.argv[at+1],"--report required");
fs.writeFileSync(process.argv[at+1],JSON.stringify(report,null,2)+"\n",{flag:"wx"});
process.stdout.write(JSON.stringify({status:report.status,executed:report.executed,passed:report.passed,failed:report.failed})+"\n");process.exitCode=report.failed?1:0;
