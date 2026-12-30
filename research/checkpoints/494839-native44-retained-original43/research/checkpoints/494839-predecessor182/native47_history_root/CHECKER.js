function reviewRepair(load,H){
const get=s=>load("cp182_blob_"+s)??load("cp181_blob_"+s)??load("cp180_blob_"+s),c=load("cp181_native_repair_comparison"),i=load("cp181_native_repair_inverse"),checks=[];
const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);},p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x,deep=(a,b)=>eq(stable(a),stable(b));
for(const p of [c.original_controller,c.corrected_controller,c.fixture,c.restoration,c.inverse])ck("full identity "+p.git_blob,eq(p3(H.pin(get(p.git_blob))),p3(p)));
const before=get(c.original_controller.git_blob),after=get(c.corrected_controller.git_blob),op=i.operations[0];
ck("one region",i.operations.length===1&&i.operation_count===1&&op.expected_occurrences===1);
ck("old predicate exact",op.old==='            auth["prior_native103_unknown_preserved"] is True,');
ck("new predicate exact",op.new==='            auth["prior_native103_unknown_preserved"] == previous["prior_native103_unknown"],');
ck("one old and new occurrence",before.split(op.old).length===2&&after.split(op.new).length===2);
ck("whole forward",before.replace(op.old,op.new)===after);ck("whole inverse",after.replace(op.new,op.old)===before);
ck("old complete helper present",before.includes(i.complete_function_before));ck("new complete helper present",after.includes(i.complete_function_after));
ck("whole helper inverse",i.complete_function_after.replace(op.new,op.old)===i.complete_function_before);
ck("same helper signature",i.complete_function_before.split("\n")[0]===i.complete_function_after.split("\n")[0]);
ck("all other source regions exact",before.replace(i.complete_function_before,"<HELPER>")===after.replace(i.complete_function_after,"<HELPER>"));
const meta={};for(const b of load("cp181_native_cfg").native65_metadata_bindings){ck("metadata identity "+b.name,eq(p3(H.pin(get(b.pin.git_blob))),p3(b.pin)));meta[b.name]=JSON.parse(get(b.pin.git_blob));}
const history=meta.restoration.prior_native103_unknown;
ck("complete UNKNOWN record",history&&typeof history==="object"&&!Array.isArray(history)&&history.original_outcome==="UNKNOWN"&&history.original_outcome_reclassified===false);
ck("result same history",deep(meta.result.prior_native103_unknown,history));ck("authentication same history",deep(meta.authentication.prior_native103_unknown_preserved,history));ck("current manifest same history",deep(load("cp181_native_manifest").prior_native103_unknown,history));
ck("reject bare true",!deep(history,true));ck("reject fixture false",!deep(history,false));ck("old predicate fails on actual object",meta.authentication.prior_native103_unknown_preserved!==true);
meta.toolchain=meta.result.toolchain;
const shape=c.checks.filter(x=>x.name.endsWith("_exact_boolean_shape"));ck("14 remaining Boolean checks",shape.length===14);
for(const t of shape){const path=t.name.replace("_exact_boolean_shape","").split(".");let value=meta;for(const k of path)value=value?.[k];const expected=path.at(-1)==="original_55_import_qualifications_preserved"||path[0]==="acquisition_history";ck("unchanged Boolean "+path.join("."),typeof value==="boolean"&&value===expected);}
const fixture=get(c.fixture.git_blob);ck("existing case06",fixture.includes("def test_06_all_seven_envelope_schemas("));ck("existing bad-history negative",fixture.includes('"auth_prior_unknown"')&&fixture.includes('["prior_native103_unknown_preserved"] = False'));
ck("same35 fixtures",new Set([...fixture.matchAll(/^\s*def (test_\d+_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1])).size===35);
return{schema:"p196-native47-history-object-root-review-v1",status:"CLOSED_ONE_PREDICATE_SOURCE_REPAIR_HOSTED35_PENDING",checks,check_count:checks.length,current_controller:c.corrected_controller,original_controller:c.original_controller,whole_inverse:c.inverse,unchanged_fixture:c.fixture,unchanged_restoration:c.restoration,exact_history:history,reused_source_peer:"0e7c440737dffea17c5e6c45edb97866003d00bb",reused_metadata_peer:"090ad05a48799844f47b0da7b33454e5cbefe8dc",failed_run:{run:52056183310,job:160958422571,attempt:1,fixtures:35,passed:34,errors:1,Lean_invocations:0},original_log_requests:0,raw_decodes:0,fixture_invocations:0,native_invocations:0,qualification:"Only the observed Boolean-vs-history-object defect is repaired. All prior UNKNOWN and import qualifications remain. Mandatory35 hosted fixtures and final immutable successor boundary are still required."};
}
