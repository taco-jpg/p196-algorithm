function reviewGuard25ObserverCore(i,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const digest=x=>{const p=H.textPin(canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 for(const [k,v] of Object.entries(i.raw_inputs))eq("Whole identity "+k,H.textPin(v.raw),pin(v.pin));
 const s=i.raw_inputs.source.raw,o=i.raw_inputs.parent_source.raw,P=JSON.parse(i.raw_inputs.plan.raw),Q=JSON.parse(i.raw_inputs.parent_plan.raw),V=JSON.parse(i.raw_inputs.inverse.raw),M=JSON.parse(i.raw_inputs.manifest.raw),D=JSON.parse(i.raw_inputs.descriptor.raw),C=JSON.parse(i.raw_inputs.catalogue.raw),S=JSON.parse(i.raw_inputs.schema.raw);
 eq("Whole inverse before",V.before_utf8,o);eq("Whole inverse after",V.after_utf8,s);ok("Exactly ten regions",V.operations.length===10);
 let f=o;for(const [j,r] of V.operations.entries()){ok("Forward region "+j,f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}eq("Complete forward",f,s);
 for(let j=V.operations.length-1;j>=0;j--){const r=V.operations[j];ok("Reverse region "+j,f.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}eq("Complete reverse",f,o);
 let expected=o;const pairs=[
 ["observeOriginalGuard24","observeOriginalGuard25"],["P196_GUARD24_RESULT_OBSERVER_REPORT_V1","P196_GUARD25_RESULT_OBSERVER_REPORT_V1"],["P196_GUARD24_ORIGINAL_RESULT_INPUT_V1","P196_GUARD25_ORIGINAL_RESULT_INPUT_V1"],["/p196-original-guard24-","/p196-original-guard25-"],["ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD"],["P196_ORIGINAL_GUARD24_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD25_COMPLETE_BATCH_V1"],["P196_ORIGINAL_GUARD24_FRESH_CACHE_V1","P196_ORIGINAL_GUARD25_FRESH_CACHE_V1"],
 ["equal(batch.guard23_snapshot,P.guard23_snapshot)&&","equal(batch.guard23_snapshot,P.guard23_snapshot)&&equal(batch.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&"],
 ["equal(cache.guard23_snapshot,P.guard23_snapshot)&&","equal(cache.guard23_snapshot,P.guard23_snapshot)&&equal(cache.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&"],
 [" const pp="+JSON.stringify(pin(i.raw_inputs.parent_plan.pin))+";"," const pp="+JSON.stringify(pin(i.raw_inputs.plan.pin))+";"]];
 for(const [j,[a,b]] of pairs.entries()){ok("Independent unique delta "+j,expected.split(a).length===2);expected=expected.replace(a,b);}eq("Only authorized ten substitutions",expected,s);
 const section=(t,a,b)=>t.slice(a?t.indexOf(a):0,t.indexOf(b,a?t.indexOf(a):0));
 eq("Hash UTF8 byte audit readers literal",section(s,"","async function observe"),section(o,"","async function observe"));
 eq("Prior catalogue omission readers literal",section(s," const expectedCatalogue="," const act="),section(o," const expectedCatalogue="," const act="));
 eq("Runtime control restoration readers literal",section(s," const act="," const markerPaths="),section(o," const act="," const markerPaths="));
 eq("Whole source type disposition gate literal",section(s," const markerPaths="," if(!complete){"),section(o," const markerPaths="," if(!complete){").replace("/p196-original-guard24-","/p196-original-guard25-").replace("ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD"));
 eq("Incomplete outcomes literal",section(s," if(!complete){",' ok("Batch exact origin/control identities"'),section(o," if(!complete){",' ok("Batch exact origin/control identities"'));
 for(const k of ["manifest","selection","interface"])eq("Current "+k,pin(P[k]),pin(i.raw_inputs[k==="interface"?"current_interface":k].pin));
 for(const k of ["controller","authority","workflow"])eq("Frozen "+k,pin(P.frozen[k]),pin(i.raw_inputs["frozen_"+k].pin));
 eq("Counts",P.counts,M.counts);eq("Latest actual24 snapshot",P.guard24_consumption_snapshot,M.guard24_consumption_snapshot);eq("Original23 snapshot",P.guard23_snapshot,M.guard23_snapshot);
 for(const k of ["providers","prior_descriptor","restoration_helper","runtime","limits","official_sdk_modules","prior_carrier_catalog","prior_catalogue_metadata","omission_contract","foundation_carrier","foundation_relation","prior_authority_inputs","prior_scope","global_qualification_policy"])eq("Inherited plan field "+k,P[k],Q[k]);
 ok("Saved38 providers",P.providers.length===38);ok("Seven targets",P.targets.length===7);ok("Counts 88 and37",P.counts.new_public_types===88&&P.counts.total_source_ordered_axioms===37);
 for(const p of P.providers){
 const rec={module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:p.original_qualification_locator,original_qualification_digest:p.original_qualification_digest,original_qualification_scope_unchanged:true,retained_carrier:p.catalogue_row,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
 eq("Independent saved receipt digest "+p.index,p.expected_restore_record_digest,digest(rec));
 eq("Saved provider literal "+p.index,p,Q.providers[p.index]);}
 for(const t of P.targets){const m=M.build_order[t.index];
 for(const k of ["module","source","relative_source","role","imports","evidence_kind","literal_ordered_audits"])eq("Target "+t.index+" "+k,t[k],m[k]);
 eq("Target whole digest "+t.index,t.whole_target_digest,digest(m));eq("Target full driver "+t.index,t.driver,m.public_type_audit);
 eq("Target source API "+t.index,t.source_api,m.author_api);eq("Target source peer "+t.index,t.closed_source_peer,m.independent_peer);eq("Target audit names "+t.index,t.ordered_audits,m.audits);
 eq("Target source path "+t.index,t.source_path,"source_"+t.index+"/SOURCE.lean.txt");eq("Target type folder "+t.index,t.type_folder,"source_"+t.index+"_public_types");
 if(t.index>0)eq("Six uninvoked identities literal "+t.index,t,Q.targets[t.index]);}
 eq("Schema source",pin(S.observer),pin(i.raw_inputs.source.pin));eq("Schema plan",pin(S.expected_plan),pin(i.raw_inputs.plan.pin));eq("Schema input","P196_GUARD25_ORIGINAL_RESULT_INPUT_V1",S.input.schema);
 eq("Historical subset path",S.required_result_paths.subset,"RESTORED_GUARD23_SUBSET.json");eq("Historical subset schema",S.required_result_paths.subset_schema,"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1");
 eq("Independent six replay",i.synthetic.results,i.author_tests.results);ok("Six replay pass",i.synthetic.cases===6&&i.synthetic.passed===6&&i.synthetic.failed===0);
 return{schema:"P196_GUARD25_OBSERVER_DISTINCT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,actual_evidence_used:false,native_or_endpoint_actions:0};
}
