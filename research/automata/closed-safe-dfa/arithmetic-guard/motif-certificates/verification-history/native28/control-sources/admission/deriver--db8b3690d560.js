function deriveNative28Adopter(oldSource,oldBindings,newBindings,prior27Block,H,D){
 const changes=[];
 const add=(label,before,after,once=false)=>{changes.push({label,before,after,...(once?{once:true}:{})});};
 let working=oldSource;
 function step(label,before,after,once=false){if(!working.includes(before))throw Error("Missing exact old block: "+label);if(once&&working.split(before).length!==2)throw Error("Nonunique block: "+label);add(label,before,after,once);working=working.split(before).join(after);}
 step("Current function, messages and entry point identity","Native27","Native28");
 step("Current schema and constants identity","NATIVE27","NATIVE28");
 step("Current lower-case output identity","native27","native28");
 const renamedOld="const NATIVE28_ADOPTION_BINDINGS="+JSON.stringify(oldBindings).replaceAll("Native27","Native28").replaceAll("NATIVE27","NATIVE28").replaceAll("native27","native28")+";";
 step("Complete exact current bindings with pending evidence explicit",renamedOld,"const NATIVE28_ADOPTION_BINDINGS="+JSON.stringify(newBindings)+";",true);
 step("Immediate provider read label",'read(D.prior_providers,"prior168",B.prior_providers)','read(D.prior_providers,"prior171",B.prior_providers)',true);
 step("Immediate consumption read label",'read(D.prior_consumption,"prior1089",B.prior_consumption)','read(D.prior_consumption,"prior1093",B.prior_consumption)',true);
 step("Immediate adoption read label",'read(D.prior_adoption,"prior Native26 complete adoption",B.prior_adoption)','read(D.prior_adoption,"prior Native27 complete adoption",B.prior_adoption)',true);
 step("Plan immediate adoption label",'exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native26 adoption");','exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native27 adoption");',true);
 step("Plan immediate ratification",'exact(plan.prior_actual_authority.ratification,B.prior_native26_ratification,"plan immediate Native26 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native27_ratification,"plan immediate Native27 ratification");',true);
 const historicalStart='  exact(priorAdoption.observer_execution,B.prior_native26_observer_execution,';
 const historicalEnd='  const historical24Adoption=read(';
 const i=working.indexOf(historicalStart),j=working.indexOf(historicalEnd,i);
 if(i<0||j<=i)throw Error("Native26 historical block missing");
 const oldBlock=working.slice(i,j);
 const preserved=oldBlock.replaceAll("priorAdoption","historical26Adoption").replaceAll("priorRatification","historical26Ratification").replace('read(D.prior_ratification,"prior Native26 actual ratification",B.prior_native26_ratification)','read(D.historical_native26_ratification,"prior Native26 actual ratification",B.prior_native26_ratification)').replace('[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual168/current1089 immediate authority"','[plan.baseline.actual168,plan.baseline.current1089,B.historical_native26_adoption],"actual168/current1089 historical authority"');
 step("Retain complete Native26 gate on distinct historical documents and add actual Native27 lineage",oldBlock,'  const historical26Adoption=read(D.historical_native26_adoption,"historical Native26 complete adoption",B.historical_native26_adoption);\n'+preserved+prior27Block,true);
 const bases=[
 ['"Copy168 exact existing objects and verify frozen fresh Lean sources"','"Copy171 exact existing objects and verify frozen fresh Lean sources"'],
 ['[168,168,86736088],"actual168 baseline"','[171,171,88723552],"actual171 baseline"'],
 ['exact(prior.current1089,B.prior_consumption,"baseline consumption authority");','exact(prior.current1093,B.prior_consumption,"baseline consumption authority");'],
 ['exact(plan.baseline.actual168,B.prior_providers,"plan baseline168");','exact(plan.baseline.actual171,B.prior_providers,"plan baseline171");'],
 ['exact(plan.baseline.current1089,B.prior_consumption,"plan baseline1089");','exact(plan.baseline.current1093,B.prior_consumption,"plan baseline1093");'],
 ['exact(plan.baseline.native26_adoption,B.prior_adoption,"plan current Native26 admission");','exact(plan.baseline.native27_adoption,B.prior_adoption,"plan current Native27 admission");'],
 ['exact(prior.retained_actual164,plan.baseline.actual164,"literal retained actual164 authority");','exact(prior.retained_actual168,plan.baseline.actual168,"literal retained actual168 authority");'],
 ['exact(priorAdoption.prior_actual164,prior.retained_actual164,"prior adoption retained actual164");','exact(priorAdoption.prior_actual168,prior.retained_actual168,"prior adoption retained actual168");'],
 ['ledger.count===1089&&ledger.excluded_source_ids.length===1089&&new Set(ledger.excluded_source_ids).size===1089','ledger.count===1093&&ledger.excluded_source_ids.length===1093&&new Set(ledger.excluded_source_ids).size===1093'],
 ['new Set(prior.providers.map(r=>r.module)).size===168','new Set(prior.providers.map(r=>r.module)).size===171'],
 ['prior.providers.reduce((n,r)=>n+r.object.bytes,0),86736088','prior.providers.reduce((n,r)=>n+r.object.bytes,0),88723552'],
 ['exact(obs.restored_providers,168,','exact(obs.restored_providers,171,'],
 ['obs.restored_providers===0||obs.restored_providers===168','obs.restored_providers===0||obs.restored_providers===171'],
 ['const totalProviders=168+admissions.length','const totalProviders=171+admissions.length'],
 ['exact(ids.length,1089+consumed.length','exact(ids.length,1093+consumed.length'],
 ['original_provider_count:168,','original_provider_count:171,'],
 ['prior_actual168:B.prior_providers,','prior_actual171:B.prior_providers,'],
 ['prior_context:B.prior_consumption,prior_count:1089,','prior_context:B.prior_consumption,prior_count:1093,'],
 ['SORTED_UNION_PRIOR1089_AND_EXACT_NATIVE28_SOURCE_CONSUMED_MARKERS','SORTED_UNION_PRIOR1093_AND_EXACT_NATIVE28_SOURCE_CONSUMED_MARKERS'],
 ['exact(providers.slice(0,168),prior.providers,"first168 complete rows remain literal");','exact(providers.slice(0,171),prior.providers,"first171 complete rows remain literal");'],
 ['retained_actual168:B.prior_providers,','retained_actual171:B.prior_providers,'],
 ['counts:{prior_qualified:168,','counts:{prior_qualified:171,'],
 ['total_object_bytes:86736088+newBytes','total_object_bytes:88723552+newBytes'],
 ['binary_full_readback:{prior168:copy(prior.binary_full_readback)','binary_full_readback:{prior171:copy(prior.binary_full_readback)'],
 ['"First168 provider rows are literal. Only exact actual Native28','"First171 provider rows are literal. Only exact actual Native28'],
 ['counts:{prior_providers:168,','counts:{prior_providers:171,']
 ];
 for(const[k,[a,b]]of bases.entries())step("Exact baseline/output projection "+k,a,b,true);
 step("Append prior Native27 execution and publication history to output",
 '    prior_native26_observer_execution:copy(B.prior_native26_observer_execution),',
 '    prior_native27_observer_execution:copy(B.prior_native27_observer_execution),\n    prior_native27_ratification:B.prior_native27_ratification,\n    prior_native27_data_adopter_history:copy(B.prior_native27_data_adopter_history),\n    prior_native27_publication_history:copy(B.prior_native27_publication_history),\n    prior_native26_observer_execution:copy(B.prior_native26_observer_execution),',true);
 const derived=D.exactTextDerivative(oldSource,changes,"P196_NATIVE27_TO_NATIVE28_ADOPTER_WHOLE_INVERSE_V1",H);
 if(derived.source!==working)throw Error("Derivative output mismatch");
 new Function(working);
 return {source:working,inverse:derived.inverse,regions:changes.length,changes};
}