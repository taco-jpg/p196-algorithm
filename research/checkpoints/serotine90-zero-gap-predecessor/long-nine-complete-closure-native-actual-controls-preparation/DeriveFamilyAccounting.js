function deriveCompleteClosureNativeAccounting(scope){
"use strict";
const need=(v,m)=>{if(!v)throw Error("Native family accounting: "+m);};
const rows=scope.targets,foundation=scope.foundation.module;
need(Array.isArray(rows)&&rows.length>0,"nonempty supplied family");
const moduleNames=rows.map(r=>r.module),modules=new Set(moduleNames);
need(modules.size===rows.length&&!modules.has(foundation),"unique fresh project modules");
const contextNames=scope.dependency_closure.new_context_modules;
const targetNames=scope.dependency_closure.new_target_modules;
need(Array.isArray(contextNames)&&Array.isArray(targetNames),"explicit context and target family lists");
const context=new Set(contextNames),target=new Set(targetNames);
need(context.size===contextNames.length&&target.size===targetNames.length&&context.size+target.size===rows.length,"exact distinct role cardinalities");
need(moduleNames.every(m=>context.has(m)!==target.has(m)),"complete disjoint context/target partition");
const available=new Set([foundation]),standardImports=scope.runtime.standard_imports.map(x=>x.module);
const family=[],stagePlan=[],rawNames=[];
for(let i=0;i<rows.length;i++){
 const r=rows[i],role=context.has(r.module)?"FRESH_CONTEXT":"FRESH_TARGET";
 need(Array.isArray(r.full_statements)&&r.full_statements.length===r.endpoints.length,"complete full endpoint list "+r.module);
 need(r.endpoints.every((e,j)=>r.full_statements[j].endpoint===e),"literal endpoint order "+r.module);
 need(r.imports.every(d=>available.has(d)||standardImports.includes(d)),"each project dependency is earlier or accepted "+r.module);
 need(r.full_statements.every(s=>Number.isSafeInteger(s.explicit_arguments)&&s.explicit_arguments>=0&&s.argument_names.length===s.explicit_arguments),"complete explicit binder count "+r.module);
 const arities=r.full_statements.map(s=>s.explicit_arguments),argumentsTotal=arities.reduce((a,b)=>a+b,0);
 family.push({position:i+1,module:r.module,role,closure_role:r.closure_role,imports:r.imports,source:r.source,audit:r.audit,endpoints:r.endpoints,arities,explicit_arguments:argumentsTotal,stage_numbers:[3*i+1,3*i+2,3*i+3],full_statements:r.full_statements});
 for(let j=0;j<3;j++){
  const number=3*i+j+1,kind=["compile","replay","audit"][j],name=String(number).padStart(2,"0")+"-"+kind;
  stagePlan.push({number,name,kind,module:r.module,role,required_full_endpoints:kind==="audit"?r.endpoints:[],native_original_count:6});
  for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawNames.push("stages/"+name+"/"+tail);
  rawNames.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
 }
 available.add(r.module);
}
for(const phase of ["before-native","after-native"]){
 const name="compiler-"+phase;
 for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawNames.push("stages/"+name+"/"+tail);
 rawNames.push(name+".json");
}
rawNames.push(...scope.output_contract.extra_native_members);
need(scope.output_contract.extra_native_members.length===3,"exact validation/acceptance/attempt extras");
const N=rows.length,rawCount=18*N+13;
need(rawNames.length===rawCount&&new Set(rawNames).size===rawCount,"complete unique prospective native member set");
need(rawCount<=512,"unchanged generic decoder file-cap feasibility");
const sum=a=>({modules:a.length,full_endpoints:a.reduce((n,r)=>n+r.endpoints.length,0),explicit_arguments:a.reduce((n,r)=>n+r.explicit_arguments,0),native_stages:3*a.length});
const counts=sum(family),contextCounts=sum(family.filter(r=>r.role==="FRESH_CONTEXT")),targetCounts=sum(family.filter(r=>r.role==="FRESH_TARGET"));
need(counts.full_endpoints===scope.counts.new_full_endpoints&&counts.explicit_arguments===scope.counts.explicit_arguments&&counts.native_stages===scope.counts.native_stages,"supplied complete family totals");
need(scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===2+2*N&&scope.counts.final_context_objects===1+N&&scope.counts.final_context_files===2+3*N,"exact Foundation-only context accounting");
need(rawCount===scope.output_contract.success_raw_members&&rawCount===scope.exporter_limits.raw_export_max_files,"native producer raw-member count");
return {
 schema:"p196-strict-foundation-complete-family-accounting-v1",
 status:"SOURCE_CONTRACT_ACCOUNTING_NO_ACTUAL_ORIGINALS_OR_ADMISSION",
 source_scope_schema:scope.schema,counts,context_family:contextCounts,target_family:targetCounts,
 formulas:{native_stages:"3*N",native_originals:"18*N+13",initial_objects:"1",initial_files:"2+2*N",final_objects:"1+N",final_files:"2+3*N"},
 contexts:{accepted_foundation:{objects:1,files:2},initial:{objects:1,files:2+2*N},final:{objects:1+N,files:2+3*N}},
 family,stage_plan:stagePlan,prospective_native_raw_count:rawCount,prospective_native_member_names:rawNames,
 separate_original_roles:["genuine current component binding","genuine current Foundation-copy receipt"],
 separate_original_count:2,separate_originals_added_to_native_count:0,
 standard_imports_are_runtime_objects:true,accepted_dependency_native_runs:0,
 budget:scope.native_group_caps,prior:scope.prior_native_costs,
 generic_decoder_bounds:{max_files:512,per_file_recovery_bytes:8388608},
 current_execution:null,current_copy:null,current_carrier:null,current_raw_originals:null,
 source_gate_invocations:0,actual_reader_invocations:0,decoder_invocations:0,native_actions:0,
 qualification:"This accounts only the explicitly supplied frozen family and full callers. It asserts neither actual output nor logical replacement of another theorem family. A shorter family requires exact owner-supplied dependencies and statement correspondence before selection."
};
}
