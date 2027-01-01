function reviewGuard38ObserverDelivery(I,H){
 const checks=[],ok=(label,v)=>checks.push({label,ok:!!v}),eq=(label,a,b)=>ok(label,H.equal(a,b));
 const A=I.api;
 eq("API exact source",A.subject.source,I.source);eq("API exact plan",A.subject.plan,I.plan);eq("API exact schema",A.subject.schema,I.schema);
 for(const k of ["controller","authority","workflow"])eq("API frozen "+k,A.frozen[k],I.freeze.frozen[k]);
 eq("API exact freeze",A.frozen.freeze,I.freeze_pin);
 eq("API complete source regions",A.whole_inverses.source_regions,24);eq("API complete plan fields",A.whole_inverses.plan_fields,30);
 eq("API complete schema fields",A.whole_inverses.schema_fields,13);
 eq("API author closed findings",A.author_checks.findings,0);
 eq("API original37 adoption",A.new_original37.adoption,I.adoption);
 eq("API current scope",A.counts,{providers:77,provider_object_bytes:47937200,source_targets:10,source_bytes:86723,driver_bytes:36123,full_public_types:20,ordered_audits:17,excluded_source_identities:980});
 eq("Independent focused cases equal author results",I.cases,I.author_cases);
 eq("Focused cases all passed",I.cases.passed,6);eq("Focused cases count",I.cases.cases,6);
 eq("Focused cases actual observer calls",I.cases.execution.actual_observer_calls,0);
 const old=JSON.parse(JSON.stringify(I.parent_schema)),V=I.schema_inverse;
 eq("Schema inverse original identity",V.parent,I.parent_schema_pin);eq("Schema inverse current identity",V.current,I.schema);
 eq("Schema inverse field count",V.fields.length,13);
 for(const f of V.fields){eq("Schema field presence "+f.key,Object.hasOwn(old,f.key),f.had_before);if(f.had_before)eq("Schema prior field "+f.key,old[f.key],f.before);if(f.had_after)old[f.key]=f.after;else delete old[f.key];}
 eq("Whole schema forward reconstruction",old,I.schema_data);
 for(const f of [...V.fields].reverse()){eq("Schema reverse current field "+f.key,old[f.key],f.after);if(f.had_before)old[f.key]=f.before;else delete old[f.key];}
 eq("Whole schema reverse reconstruction",old,I.parent_schema);
 eq("Full author delivery paths",I.delivery.length,17);
 for(const r of I.delivery)ok("Full author path "+r.path,r.full_read===true);
 eq("No actual observer call",A.execution.actual_result_observer_invocations,0);
 return{schema:"P196_GUARD38_ROOT_OBSERVER_DELIVERY_JOIN_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok)};
}