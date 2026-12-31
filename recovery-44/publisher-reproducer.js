return function(H,sourceRaw,mode){
"use strict";
if(mode!=="check")throw Error("EXACT_CHECK_MODE");
const S=JSON.parse(sourceRaw),checks=[],roles={};
function need(v,label){checks.push({label,pass:!!v});if(!v)throw Error(label);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const id=x=>H.pin(x);
need(S.schema==="p196.public-output-publisher.fresh-checkout-successor-SOURCE.v1"&&S.status==="SOURCE_ONLY_ACTUAL32_PENDING","SOURCE_SCOPE");
for(const r of S.records){need(!Object.hasOwn(roles,r.role),"UNIQUE_"+r.role);need(typeof r.complete_utf8==="string"&&same(id(r.complete_utf8),r.identity),"WHOLE_"+r.role);roles[r.role]=r.complete_utf8;}
need(S.records.length===21,"EXACT_RECORD_COUNT");
const pins={"history/publish_public_outputs.py":"515800f22b1d00ecbe350313c8b8aff6f78c5d38","history/test_public_outputs.py":"c797ed587e25904a93fc4f0d3bcf03602be9b751","current/publish_public_outputs.py":"4a3a337579626b8f041baeb8fcfbe513253be108","current/test_public_outputs.py":"595bb83110f1501de806469e3605882dfb9de327","literal/process_runtime.py":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6","literal/recover_public_inspection.py":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a","literal/public_maintenance.py":"23c99d53bdc4fbd90c038a2b0ab6bfd387933e91"};
for(const [n,p]of Object.entries(pins))need(id(roles[n]).git_blob===p,"PIN_"+n);
const p0=roles["history/publish_public_outputs.py"],p1=roles["current/publish_public_outputs.py"],t0=roles["history/test_public_outputs.py"],t1=roles["current/test_public_outputs.py"],runtime=roles["literal/process_runtime.py"],runner=roles["integration/run_public_publisher_cases.py"];
function pair(p,label){
need(same(id(p.before.complete_utf8),p.before.identity)&&same(id(p.after.complete_utf8),p.after.identity),label+"_WHOLES");
let x=p.before.complete_utf8;
for(const [i,s]of p.spans.entries()){need(Number.isSafeInteger(s.offset_utf16)&&s.offset_utf16>=0&&x.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,label+"_PREIMAGE_"+i);need(id(x.slice(0,s.offset_utf16)).bytes===s.offset_utf8,label+"_UTF8_"+i);x=x.slice(0,s.offset_utf16)+s.after+x.slice(s.offset_utf16+s.before.length);}
need(x===p.after.complete_utf8,label+"_FORWARD");
for(const [i,s]of [...p.spans].reverse().entries()){need(x.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,label+"_INVERSE_PREIMAGE_"+i);x=x.slice(0,s.offset_utf16)+s.before+x.slice(s.offset_utf16+s.after.length);}
need(x===p.before.complete_utf8,label+"_INVERSE");
}
const corr=JSON.parse(roles["evidence/whole-correspondence.json"]);
need(corr.pairs.length===2&&corr.span_count===4&&corr.pairs.every(p=>p.spans.length===2),"TWO_PAIRS_FOUR_SPANS");
corr.pairs.forEach((p,i)=>pair(p,"PAIR"+i));
need(corr.pairs[0].before.complete_utf8===p0&&corr.pairs[0].after.complete_utf8===p1&&corr.pairs[1].before.complete_utf8===t0&&corr.pairs[1].after.complete_utf8===t1,"WHOLE_PAIR_ROLES");

function funcs(text){const m=[...text.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<m.length;i++){let end=i+1<m.length?m[i+1].index:text.indexOf('\nif __name__',m[i].index);out[m[i][1]]=text.slice(m[i].index,end<0?text.length:end).trimEnd();}return out;}
function methods(text){const m=[...text.matchAll(/^    def (test\d\d_\w+)\(/gm)],out={};for(let i=0;i<m.length;i++){let end=i+1<m.length?m[i+1].index:text.indexOf('\ndef main():',m[i].index);out[m[i][1]]=text.slice(m[i].index,end<0?text.length:end).trimEnd();}return out;}
const f0=funcs(p0),f1=funcs(p1),m0=methods(t0),m1=methods(t1);
need(Object.keys(f0).length===20&&same(Object.keys(f0),Object.keys(f1)),"TWENTY_FUNCTIONS");
for(const n of Object.keys(f0))if(n!=="fresh_checkout")need(f0[n]===f1[n],"LITERAL_FUNCTION_"+n);
need(Object.keys(m0).length===30&&Object.keys(m1).length===32,"THIRTY_PLUS_TWO_METHODS");
for(const n of Object.keys(m0))need(m0[n]===m1[n],"LITERAL_METHOD_"+n);
const assign=(text,n)=>JSON.parse(text.match(new RegExp("^"+n+" = (.+)$","m"))[1]);
for(const n of ["CATALOG","CHECKPOINTS","STAGES","RUNTIME_PIN","TRANSPORT_PIN","DRIVER_PIN","MAINTENANCE_LIMITS"])need(same(assign(p0,n),assign(p1,n)),"LITERAL_"+n);
const names=assign(p1,"CASE_NAMES");
need(same(assign(p0,"CASE_NAMES"),Object.keys(m0))&&same(names,Object.keys(m1)),"EXACT_CASE_DOMAIN");
const old=corr.pairs[0].spans[1].before,after=corr.pairs[0].spans[1].after;
need(f0.fresh_checkout.replace(old,after)===f1.fresh_checkout,"ONLY_CHECKOUT_LIMITS");
need(!old.includes('"object_bytes"')&&after.includes('"object_bytes":BLOB_CAP')&&after.includes('"cpu_seconds":1200')&&after.includes('"address_space_bytes":8589934592')&&after.includes('"wall_seconds":180'),"FINITE_TRUE_CALLER_LIMITS");
need(runtime.includes('(resource.RLIMIT_CPU, 1200)')&&runtime.includes('(resource.RLIMIT_AS, 8589934592)')&&runtime.includes('(resource.RLIMIT_FSIZE, limits["object_bytes"])'),"LITERAL_CHILD_LIMITS");
need(f1.fresh_checkout.includes("time.monotonic()+600")&&f1.main.indexOf('state["fresh_checkout"] = fresh_checkout')<f1.main.indexOf("n = C.Network("),"EXACT_WALL_AND_PUBLICATION_ORDER");
const fixture=t1.slice(t1.indexOf("def real_checkout_fixture("),t1.indexOf("\nclass Cases"));
for(const s of ['P.R.run_process(','run(["init","--quiet"])','"commit.gpgsign=false"','P.hierarchy(','"object_bytes":P.BLOB_CAP','"GIT_NO_LAZY_FETCH":"1"'])need(fixture.includes(s),"REAL_FIXTURE_"+s);
need(!/mock\.|patch\(|Network\(/.test(fixture),"REAL_UNMOCKED_CHILD");
for(const n of names.slice(30))need(m1[n].includes("P.fresh_checkout(")&&!m1[n].includes("mock."),"REAL_CHECKOUT_"+n);
for(const s of ['phase["pid"]','"PROCESS_RETURNED"','"private-after.index"','["rev-parse","HEAD"]','f["generated"]'])need(m1[names[30]].includes(s),"SUCCESS_EVIDENCE_"+s);
for(const s of ['P.C.Refuse,"STILL_EXACT_VALIDATED_WORKING_TREE"','self.assertEqual(len(saved),4)','"PROCESS_RETURNED"','self.assertFalse((f["out"]/"actual-commit.json").exists())'])need(m1[names[31]].includes(s),"REFUSAL_EVIDENCE_"+s);

const files={"publish_public_outputs.py":id(p1),"test_public_outputs.py":id(t1),"recover_public_inspection.py":id(roles["literal/recover_public_inspection.py"]),"process_runtime.py":id(runtime)};
need(same(assign(runner,"FILES"),files),"RUNNER_EXACT_FOUR_FILES");
for(const s of ['P.control_scope(','P.cases_scope(report,after,context)','R.run_process(','"object_bytes":100663296','"wall_seconds":300','time.monotonic()+310','signal.alarm(330)','"ALL_CASE_INPUT_BYTES_UNCHANGED"','"NO_CASE_CHILD_CREDENTIALS"'])need(runner.includes(s),"RUNNER_"+s);
need(!runner.includes("P.publish(")&&!runner.includes("C.Network("),"CASE_RUNNER_NO_PUBLICATION");
const recipe=JSON.parse(roles["integration/recipe.json"]),wf=JSON.parse(roles["integration/workflow-fragments.json"]);
need(same(recipe.current_files,files)&&same(recipe.case_receipt.source_files,files)&&same(recipe.case_receipt.ordered_names,names),"RECIPE_CURRENT_SOURCES");
need(recipe.case_receipt.expected===32&&recipe.case_receipt.actual_status===null&&recipe.future_selected.actual32===null&&recipe.future_selected.Root_INPUT===null&&recipe.future_selected.actual_publication===null,"RUNTIME_AND_AUTHORITY_UNBOUND");
const d=recipe.maintenance_preserved;
need(d.command_count===39&&d.phase_count===48&&d.full_map_proofs===10&&d.output_paths===20&&d.original_owned_cases===78&&d.final_checks===7&&same(d.stages,assign(p1,"STAGES")),"UNCHANGED_MAINTENANCE_DOMAIN");
need(recipe.resource_contract.publisher_fresh_checkout.object_bytes===100663296&&recipe.resource_contract.publisher_fresh_checkout.wall_seconds_per_command===180&&recipe.resource_contract.publisher_fresh_checkout.aggregate_seconds===600,"RECIPE_LIMITS");
need(recipe.network_scope.original_zip===0&&recipe.network_scope.ref_updates===0&&recipe.network_scope.automatic_retry===false,"NO_ORIGINAL_RETRY_REF");
need(wf.selected_final_target===null&&wf.selected_Root_INPUT===null&&wf.selected_actual_workflow===null&&wf.budgets.automatic_job_budget_increase===false,"WORKFLOW_UNBOUND");
const edits=wf.required_edits,cy=edits.find(x=>x.location==="after successful public_maintenance").complete_yaml,py=edits.find(x=>x.location==="after successful public_output_cases").complete_yaml;
need(cy.includes("steps.public_maintenance.outcome == 'success'")&&!cy.includes("GITHUB_TOKEN"),"CASE_SUCCESS_DEPENDENCY_NO_TOKEN");
need(py.includes("steps.public_output_cases.outcome == 'success'")&&py.includes("GITHUB_TOKEN: "+"$"+"{{ github.token }}")&&py.includes("--cases")&&py.includes("--evidence"),"PUBLICATION_SAME_JOB_JOIN");
need(edits.find(x=>x.location==="existing always-upload step with.path").value.split("\n").length===3,"THREE_EVIDENCE_DIRECTORIES");
const builder=roles["integration/config-builder.js"],build=new Function(builder)(),maintenance=roles["reference/current-maintenance-config.json"],refs=["docs/audit/checkpoint_inventory.tsv","docs/audit/external_links.tsv","docs/audit/reference_audit.json"];
const good=build(H,maintenance,107261,refs);
need(good.complete_utf8===roles["reference/unselected-config-model.json"],"QUALIFIED_CONFIG_MODEL_EXACT");
need(same(good.configuration.maintenance_configuration,id(maintenance))&&good.configuration.current_owner===null&&good.configuration.production_INPUT===null,"CONFIG_WHOLE_PIN_PUBLIC_SCOPE");

const models=[{name:"exact-source-model",pass:true,qualification:"Source construction only; no actual reference resolution, final selection or Python."}];
function refuses(name,fn){let error=null;try{fn();}catch(e){error=String(e.message);}need(error!==null,"MODEL_REFUSAL_"+name);models.push({name,pass:true,observed:error,qualification:"Qualified JavaScript source model only."});}
for(const [n,v]of [["boolean",true],["zero",0],["over-cap",120001],["fractional",1.5],["null",null],["negative",-1]])refuses("count-"+n,()=>build(H,maintenance,v,refs));
for(const [n,v]of [["missing",refs.slice(1)],["duplicate",[refs[0],refs[0],refs[2]]],["unsorted",[...refs].reverse()],["unsafe",["../escape",refs[1],refs[2]]],["tool",["tools/data.json",refs[1],refs[2]].sort()]])refuses("references-"+n,()=>build(H,maintenance,107261,v));
function changed(fn){const x=JSON.parse(maintenance);fn(x);return JSON.stringify(x);}
for(const [name,fn]of [["mode",x=>x.mode="inspection"],["remote",x=>x.remote_writes=true],["stage-count",x=>x.commands.pop()],["stage-name",x=>x.commands[0].stage="other"],["final-critical",x=>x.commands[38].critical=true],["obsolete",x=>x.declared_obsolete_generated_paths=["old"]],["target",x=>x.target.tree="bad"],["boolean-pin",x=>x.source_pins[Object.keys(x.source_pins)[0]].bytes=true]])refuses(name,()=>build(H,changed(fn),107261,refs));
const fix=JSON.parse(roles["evidence/builder-correction.json"]);
pair(fix,"DRAFT_BUILDER");need(fix.after.complete_utf8===builder,"CURRENT_BUILDER_CORRECTION");
need(JSON.parse(roles["evidence/builder-observation.json"]).error==="EXACT_THIRTY_NINE_PHASES","DRAFT_ERROR_RETAINED");
need(S.selected_actual.Root_INPUT===null&&S.selected_actual.workflow===null&&S.selected_actual.Python_cases===null&&S.selected_actual.native_acceptance===null,"NO_EXECUTION_AUTHORITY_CLAIM");
return {schema:S.schema+".check-result",status:"PASS_SOURCE_ONLY",source:id(sourceRaw),record_count:S.records.length,checks,check_count:checks.length,qualified_models:models,qualified_model_count:models.length,whole_pairs:2,whole_spans:4,draft_builder_pair:1,literal_publisher_functions:19,literal_old_test_methods:30,current_owned_cases_required:32,actual_Python_cases:null,actual_publication:null,Root_INPUT:null,native_acceptance:null,qualification:"Complete source-byte and finite JavaScript model proof only. No Python parser/runtime, original endpoint, production grant, native acceptance or detached publication was executed."};
};