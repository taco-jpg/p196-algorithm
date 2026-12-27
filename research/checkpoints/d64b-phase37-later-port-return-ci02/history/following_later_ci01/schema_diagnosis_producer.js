(function(input, evidence, H) {
"use strict";
const checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
function pin(name,row,want){check(name,eq(H.hashes(row.body),want));}
pin("identity:input",evidence.currentInput,input.current_input);
pin("identity:preflight",evidence.preflight,input.preflight);
pin("identity:expected",evidence.expected,input.expected_chain);
pin("identity:selected",evidence.selected,input.selected_closure);
pin("identity:records",evidence.records,input.saved_noncontrol_records);
const p=JSON.parse(evidence.currentInput.body),e=JSON.parse(evidence.expected.body);
const s=JSON.parse(evidence.selected.body),r=JSON.parse(evidence.records.body);
const er=r.records["records/runner_exception.json"];pin("identity:exception",er,input.exception);
const ex=JSON.parse(er.body),col=JSON.parse(r.records["collection_complete.json"].body);
check("actual:type-error",ex.error_type==="TypeError");
check("actual:exact-message",ex.error==="list indices must be integers or slices, not str");
check("actual:no-traceback",!("traceback" in ex));
check("actual:no-retry",ex.retries===0&&ex.unchanged_replay===false);
check("actual:zero-compiler",col.compiler_invocations===0);
check("actual:no-objects",col.new_objects===0&&col.quarantined_objects===0);
check("scope:121-119-61",p.order.length===121&&p.cache_count===119&&p.cache_pack_count===61);
check("scope:two-leaves",p.fresh_modules.length===2);
check("scope:95-93",p.selected_source_count===95&&p.selected_checked_parents===93);
check("scope:26-cache-only",p.cache_only_modules.length===26);
check("selected:95-order",s.order.length===95);
check("selected:95-source-map",Object.keys(s.sources).length===95);
check("selected:exact-count-map",eq(s.counts,{sources:95,accepted_dependencies:73,locally_checked_dependencies:20,new_uncompiled:2}));
check("selected:input-order",eq(s.order,p.selected_modules));
check("expected:95-93",e.selected_sources===95&&e.selected_checked_parents===93);
for(const m of p.fresh_modules){
 check("audit:list:"+m,Array.isArray(e.module_audits[m]));
 check("audit:names-exact:"+m,eq(e.module_audits[m],p.module_audits[m]));
 check("audit:no-names-key:"+m,!Object.prototype.hasOwnProperty.call(e.module_audits[m],"names"));
 check("audit:no-markers-key:"+m,!Object.prototype.hasOwnProperty.call(e.module_audits[m],"markers"));
 check("marker:separate-exact-list:"+m,eq(e.completion_markers[m],p.module_markers[m])&&p.module_markers[m].length===1);
}
const lines=evidence.preflight.body.split("\n");
const sites=[
 ["audit-names",201,'  assert expected["module_audits"][m]["names"]==p["module_audits"][m]'],
 ["audit-markers",202,'  assert expected["module_audits"][m]["markers"]==p["module_markers"][m]'],
 ["selected-input-counts",204,' assert p["selected_source_count"]==93 and p["selected_checked_parents"]==91'],
 ["selected-map-count",206,' assert len(selected["sources"])==93 and set(selected["sources"])==set(selected["order"])'],
 ["selected-count-map",207,' assert selected["counts"]=={"sources":93,"accepted_dependencies":73,"locally_checked_dependencies":18,"new_uncompiled":2}']
];
for(const [name,line,text]of sites){check("site:"+name,lines[line-1]===text,{line,text});check("site-unique:"+name,lines.filter(x=>x===text).length===1);}
check("control-order",201<204&&202<204);
const failed=checks.filter(x=>!x.pass);
return {schema:"d64b-following-later-ci01-precompiler-schema-diagnosis-result-v1",status:failed.length?"DIAGNOSIS_COMPARISON_FAILED":"PRECOMPILER_SCHEMA_DEFECTS_IDENTIFIED",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,findings:[{kind:"LIST_STRING_SUBSCRIPTION",lines:[201,202],actual:"module_audits[module] is a list",required:"object with names and markers",repair:"Restore the expected per-module object schema using the exact existing name and marker lists."},{kind:"STALE_SELECTED_COUNT_GUARDS",lines:[204,206,207],old:[93,91,18],current:[95,93,20],repair:"Update only the stale constants; preserve exact graph/source/cache bytes."}],qualification:"The saved exception contains no traceback. These are exact source/input inconsistencies consistent with the captured TypeError and a subsequent prospective assertion failure; no target preflight was executed.",prior_independent_pass_preserved:input.prior_independent_peer,actions:{preflight_executions:0,compiler_invocations:0,solver_invocations:0,source_evaluations:0,original_requests:0,artifact_downloads:0,host_probes:0,ref_mutations:0}};
})