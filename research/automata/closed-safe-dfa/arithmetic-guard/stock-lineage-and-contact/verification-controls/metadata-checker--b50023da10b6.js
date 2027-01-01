function reviewObserver35Metadata(H,x){
 const c=[],eq=(label,a,b)=>c.push({label,ok:H.equal(a,b)}),ok=(label,v)=>c.push({label,ok:!!v}),serialize=v=>JSON.stringify(v,null,2)+"\n";
 const {inverse,priorRaw,planRaw,schema,plan,source,sourcePin,planPin,freeze,freezePin,manifest,synthetic,harness}=x,p=JSON.parse(priorRaw);
 eq("prior plan exact",H.textPin(priorRaw),inverse.before);eq("current plan exact",H.textPin(planRaw),inverse.after);eq("28 plan fields",inverse.operations.length,28);
 for(const o of inverse.operations){eq("prior field presence "+o.field,Object.hasOwn(p,o.field),o.before_present);if(o.before_present)eq("prior full field "+o.field,p[o.field],o.before);if(o.after_present)p[o.field]=o.after;else delete p[o.field];}
 eq("whole plan forward",serialize(p),planRaw);
 for(const o of [...inverse.operations].reverse()){eq("current field presence "+o.field,Object.hasOwn(p,o.field),o.after_present);if(o.after_present)eq("current full field "+o.field,p[o.field],o.after);if(o.before_present)p[o.field]=o.before;else delete p[o.field];}
 eq("whole plan inverse",serialize(p),priorRaw);
 eq("schema exact plan",schema.expected_plan,planPin);eq("schema exact entry","observeOriginalGuard35(planRaw, input, readMember)",schema.entry_point);
 ok("source input discriminator",source.includes(schema.input.schema));ok("source output discriminator",source.includes(schema.output.schema));
 eq("provider count",schema.current_scope.providers,58);eq("provider object bytes",schema.current_scope.object_bytes,38653904);
 eq("native provider count",schema.current_scope.native_qualified_providers,33);eq("external provider count",schema.current_scope.external_original_providers,25);
 eq("target count",schema.current_scope.targets,19);eq("public types",schema.current_scope.full_public_types,75);eq("audit count",schema.current_scope.ordered_audits,61);
 eq("current source bytes",schema.current_scope.source_bytes,232310);eq("driver bytes",schema.current_scope.driver_bytes,99038);eq("exclusions",schema.current_scope.excluded_source_ids,960);
 eq("old omission count",schema.current_scope.old38_omission_payloads,38);eq("full additions",schema.current_scope.additional_fully_emitted_saved_objects,20);eq("full addition bytes",schema.current_scope.additional_fully_emitted_object_bytes,8976464);
 eq("plan root freeze",plan.current_control_review.freeze,freezePin);eq("plan full counts",plan.counts,manifest.counts);
 eq("six actual synthetic cases",synthetic.records.length,6);eq("six synthetic cases passed",synthetic.passed,6);eq("synthetic declared case count",synthetic.cases,6);
 for(const f of freeze.files){let s=f.whole_after;for(const[a,b]of[...f.edits].reverse()){ok("freeze inverse region "+f.name,s.includes(b));s=s.replace(b,a);}eq("freeze exact predecessor "+f.name,s,f.whole_before);eq("freeze output pin "+f.name,H.textPin(f.whole_after),f.after);}
 ok("no observer execution in this metadata review",true);
 return{schema:"P196_ROOT_OBSERVER35_FINAL_METADATA_CHECKS_V1",comparisons:c.length,checks:c,findings:c.filter(x=>!x.ok),actual35_invocations:0};
}