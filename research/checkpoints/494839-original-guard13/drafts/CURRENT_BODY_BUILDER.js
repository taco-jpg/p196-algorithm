function buildGuard13CurrentBodies(ctx){
let v=ctx.validate,m=ctx.main,a=ctx.activation;const ve=[],me=[],ae=[];
const one=(x,y)=>{v=replaceExact(v,ve,x,y);},all=(x,y)=>{v=replaceExact(v,ve,x,y,true);};
all("P196_ORIGINAL_GUARD12_","P196_ORIGINAL_GUARD13_");
all('"current_parent_selection_overlay","guard10_restoration","guard11_restoration"','"current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration"');
one('"Exact six-source followup with qualified original objects"','"Exact five-source followup with qualified original objects"');
one('a["prior_fresh_objects_copied"]==37','a["prior_fresh_objects_copied"]==43');
one('"Thirty-seven copy-only providers and six new sources"','"Forty-three copy-only providers and five new sources"');
one('"Exact six-source selection"','"Exact five-source selection"');
const add='    r12=json.loads(get_blob(m["guard12_restoration"]))\n'+
'    prior12=json.loads(get_blob(r12["original_manifest"]));batch12=json.loads(get_blob(r12["batch"]))\n'+
'    require(prior12["runtime"]==m["runtime"] and prior12["limits"]==m["limits"] and\n'+
'            all(prior12[k]==m[k]==v for k,v in r12["prior_restorations"].items()) and\n'+
'            batch12["run_id"]==52977167127 and batch12["head"]=="3d82f5974a0e60b930378ba087905debaaff0829" and\n'+
'            batch12["attempt"]==1 and batch12["manifest"]==r12["original_manifest"] and\n'+
'            batch12["selection"]==r12["original_selection"] and\n'+
'            [r["index"] for r in batch12["results"]]==[0,1,2,3,4,5] and\n'+
'            [r["status"] for r in batch12["results"]]==["PASS"]*6 and\n'+
'            batch12["uninvoked"]==[] and\n'+
'            batch12["source_compiler_invocations"]==batch12["new_guard_source_compiler_invocations"]==6 and\n'+
'            batch12["dependency_cache_compiler_invocations"]==batch12["restored_provider_compiler_invocations"]==0 and\n'+
'            batch12["prior_fresh_objects_copied"]==37 and\n'+
'            batch12["imported_type_audit_compiler_invocations"]==6 and\n'+
'            batch12["prior_passed_type_audit_reexecutions"]==0,\n'+
'            "Exact Guard12 six source and complete imported-type passes")\n';
one('    require(a["prior_imported_type_audit_reexecutions"]==0 and',add+'    require(a["prior_imported_type_audit_reexecutions"]==0 and');
one('batch9["results"]+batch10["results"]+batch11["results"]}', 'batch9["results"]+batch10["results"]+batch11["results"]+batch12["results"]}');
one('len(set(ids))==6 and','len(set(ids))==5 and');one('"Exact six fresh current source identities"','"Exact five fresh current source identities"');
all('r10["rows"]+r11["rows"]','r10["rows"]+r11["rows"]+r12["rows"]');
one(JSON.stringify(ctx.oldCounts),JSON.stringify(ctx.counts));
one('sum(t["source"]["bytes"] for t in targets)==32050 and\n            sum(len(t["audits"]) for t in targets)==29','sum(t["source"]["bytes"] for t in targets)==49733 and\n            sum(len(t["audits"]) for t in targets)==41');
one('len(bundle["rows"])==6 and bundle["source_byte_total"]==32050,"Whole six-source carrier"','len(bundle["rows"])==5 and bundle["source_byte_total"]==49733,"Whole five-source carrier"');
one('len(seen)==len(provider_rows)==37','len(seen)==len(provider_rows)==43');
one('[r["module"] for r in r11["rows"]]==[prior11["build_order"][i]["module"] for i in (0,1,2)],','[r["module"] for r in r11["rows"]]==[prior11["build_order"][i]["module"] for i in (0,1,2)] and\n            [r["module"] for r in r12["rows"]]==[prior12["build_order"][i]["module"] for i in (0,1,2,3,4,5)],');
one('"Exact thirty-seven already qualified providers"','"Exact forty-three already qualified providers"');
one('{"providers":37,"selected":6,"modules":43,"selected_import_edges":8,"missing":0,"cycles":0}','{"providers":43,"selected":5,"modules":48,"selected_import_edges":7,"missing":0,"cycles":0}');
one('"Current exact provider and six-source dependency bindings"','"Current exact provider and five-source dependency bindings"');
for(const k of ["manifest","batch","cache"])one('overlay["original_guard11_'+k+'"]==r11["'+(k==="manifest"?"original_manifest":k)+'"]','overlay["original_guard12_'+k+'"]==r12["'+(k==="manifest"?"original_manifest":k)+'"]');
one('overlay["root_custody_review"]==r11["root_custody_review"]','overlay["root_custody_review"]==r12["root_custody_review"]');
one('overlay["root_accepted_three"]==r11["root_acceptance"]','overlay["root_accepted_six"]==r12["root_acceptance"]');
one('overlay["current_qualified_parents"]==graph["providers"][-3:]','overlay["current_qualified_parents"]==graph["providers"][-6:]');
one('"Only the six fixed current proof sources are selected"','"Only the five fixed current proof sources are selected"');
one('[len(x["rows"]) for x in types["new_modules"]]==[14,9,4,3,2,4],','[len(x["rows"]) for x in types["prior_guard12_passed_modules"]]==[14,9,4,3,2,4] and\n            [len(x["rows"]) for x in types["new_modules"]]==[4,8,5,16,19],');
one('"323 prior passed types and36 current complete public types"','"359 prior passed types and52 current complete public types"');
one('require(len(drivers)==6 and','require(len(drivers)==5 and');
one('[x["receipt"] for x in m["prior_guard11_public_type_audits"]]==batch11["imported_type_audit_results"] and','[x["receipt"] for x in m["prior_guard11_public_type_audits"]]==batch11["imported_type_audit_results"] and\n            [x["receipt"] for x in m["prior_guard12_public_type_audits"]]==batch12["imported_type_audit_results"] and');
one('"Six current drivers and all prior passed type evidence"','"Five current drivers and all prior passed type evidence"');
one('"THIRTY_SEVEN_QUALIFIED_PROVIDERS_SIX_FRESH_SOURCES"','"FORTY_THREE_QUALIFIED_PROVIDERS_FIVE_FRESH_SOURCES"');
one('"guard10_restoration":m["guard10_restoration"],"guard11_restoration":m["guard11_restoration"],','"guard10_restoration":m["guard10_restoration"],"guard11_restoration":m["guard11_restoration"],\n        "guard12_restoration":m["guard12_restoration"],');
one('r10["batch"],r11["batch"]]', 'r10["batch"],r11["batch"],r12["batch"]]');
one('"prior_fresh_objects_to_copy":37','"prior_fresh_objects_to_copy":43');
const mone=(x,y)=>{m=replaceExact(m,me,x,y);},mall=(x,y)=>{m=replaceExact(m,me,x,y,true);};
mall("P196_ORIGINAL_GUARD12_","P196_ORIGINAL_GUARD13_");mone("original-guard12-restored-cache-","original-guard13-restored-cache-");
mone('    restored.extend(eleventh)\n','    restored.extend(eleventh)\n    ready,twelfth=restore_original_guard12_passes(m,imports,ready)\n    restored.extend(twelfth)\n');
mone('len(ready)==len(restored)==37 and\n            sum(r["object"]["bytes"] for r in restored)==35934504,"Exact combined thirty-seven-object cache"','len(ready)==len(restored)==43 and\n            sum(r["object"]["bytes"] for r in restored)==37337464,"Exact combined forty-three-object cache"');
mone('"guard11_pass_object_restoration":m["guard11_restoration"],"restored_rows":restored,','"guard11_pass_object_restoration":m["guard11_restoration"],\n        "guard12_pass_object_restoration":m["guard12_restoration"],"restored_rows":restored,');
mone('"prior_ready_object_count":37','"prior_ready_object_count":43');mone('"copied_dependency_count":37','"copied_dependency_count":43');
mone('"prior_guard11_public_type_audit_compiler_invocations":0,','"prior_guard11_public_type_audit_compiler_invocations":0,\n        "prior_guard12_public_type_audits":[x["receipt"] for x in m["prior_guard12_public_type_audits"]],\n        "prior_guard12_public_type_audit_compiler_invocations":0,');
a=replaceExact(a,ae,"original-guard12-ACTIVATE.json","original-guard13-ACTIVATE.json");
return{validate:v,main:m,activation:a,edits:{validate:ve,main:me,activation:ae}};
}