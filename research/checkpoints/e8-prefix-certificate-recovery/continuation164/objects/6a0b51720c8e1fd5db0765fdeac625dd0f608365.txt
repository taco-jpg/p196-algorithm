(function DeriveSeventhSource02(oldSource, oldAPI, oldDependencies, required105, actualInput, pins, G) {
 const before="  by_contra hn\n",after="  apply Classical.byContradiction\n  intro hn\n";
 if(oldSource.split(before).length!==2)throw Error("unique source01 tactic");
 const start=oldSource.indexOf(before),end=start+before.length,delta=after.length-before.length;
 const source=oldSource.slice(0,start)+after+oldSource.slice(end);
 if(source.replace(after,before)!==oldSource)throw Error("exact inverse");
 const api=JSON.parse(JSON.stringify(oldAPI));
 api.source={...api.source,...G.textPin(source)};
 const shift=n=>n>=end?n+delta:n;
 for(const row of [...api.own_declarations,...api.public_endpoints]){
   for(const key of ["start_utf16","type_end_utf16","body_start_utf16","end_utf16"])if(Number.isInteger(row[key]))row[key]=shift(row[key]);
   if("text" in row)row.text=source.slice(row.start_utf16,row.end_utf16);
   row.pin=G.textPin(source.slice(row.start_utf16,row.end_utf16));
 }
 for(const row of api.complete_private_macro_bindings)if(row.macro_source.git_blob===pins.old_source.git_blob)row.macro_source={...row.macro_source,...G.textPin(source)};
 const dep=JSON.parse(JSON.stringify(oldDependencies));
 dep.status="COMPLETE_SOURCE_CLOSURE_OVER_ADMITTED_ACTUAL_SIXTH_CARRY625";
 dep.historical_dependency_document=pins.old_dependencies;
 dep.historical_accepted_input=dep.accepted_input;
 dep.accepted_input={kind:"ACTUAL_SIXTH_ON_CARRY625",map:actualInput.map,receipt:actualInput.receipt,plan:actualInput.plan,admission:actualInput.root,complete_map_records:625,required_record_source:pins.required105};
 dep.complete_required105_records=required105.records;
 dep.ordered_required_modules=required105.ordered_required_modules;
 dep.required_project_dependency_count=105;
 dep.historical_complete104_records_retained=true;
 dep.accepted_supplement.new_derived_input_map=actualInput.map;
 dep.runtime_admission_obligation={name:"Copy-only accepted Sixth03-on-Carry624 successor input admission",owner:"root",status:"RESOLVED_BY_EXACT_ROOT_ADMISSION",admission:actualInput.root,complete105:pins.required105,no_input_union:true,accepted_rebuild_or_replay:false};
 dep.source=G.textPin(source);
 dep.source_revision={old_source:pins.old_source,current_source:G.textPin(source),source_inverse:pins.source_inverse,old_module_accepted:false,new_module_compiled:false};
 return {source,api,dependencies:dep,region:{start_utf16:start,before,after},delta};
})