function checkHeldNative38Type1AdopterPreparation(d,H){
 const checks=[],findings=[],E=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name});},T=(n,x)=>E(n,!!x,true),J=k=>JSON.parse(d.documents[k].raw);
 for(const[k,w]of Object.entries(d.documents))E("whole."+k,H.textPin(w.raw),w.pin);
 const map=J("input_map"),input={schema:map.input_schema,documents:{}};
 for(const[k,p]of Object.entries(map.documents)){const w=d.actual_input.documents[k];T("input.exists."+k,!!w);E("input.pin."+k,w.pin,p);E("input.whole."+k,H.textPin(w.raw),p);input.documents[k]=w;}
 E("input.complete_keys",Object.keys(d.actual_input.documents).sort(),Object.keys(map.documents).sort());
 E("input.schema",d.actual_input.schema,map.input_schema);
 const source=d.documents.source.raw,validator=d.documents.validator.raw,body=d.documents.builder_body.raw;
 E("source.exact_assembly",source,validator+body);
 E("source.pin",d.documents.source.pin.git_blob,"7f777539972c74570fa629d31f3dda73e02772ec");
 E("binding.pin",d.documents.bindings.pin.git_blob,"c4d5ca29e6825979566b4b09512180b08b627b73");
 E("binding.constant_count",validator.split("const EXPECTED_HELD38_ADOPTION_BINDINGS="+JSON.stringify(d.documents.bindings.pin)+";").length-1,1);
 const validate=new Function(validator+";return checkHeldNative38Type1AdoptionInputs;")();
 const result=validate(input);
 E("preflight.status",result.status,"ALL_BOUND_ACTUAL_INPUTS_VALIDATED_NO_ADOPTION");
 E("preflight.count_findings",[result.comparisons,result.findings],[542,[]]);
 E("preflight.checks",result.checks,J("preflight").checks);
 for(const c of result.checks)T("preflight."+c.label,c.pass);
 E("preflight.source_pin",J("preflight").source,d.documents.source.pin);
 E("preflight.validator_pin",J("preflight").validator,d.documents.validator.pin);
 E("preflight.no_actual",[J("preflight").actual_adopter_invocations,J("preflight").actual_observer_invocations,J("preflight").native_source_type_calls],[0,0,0]);
 const B=J("bindings"),p=result.documents.prior_providers,o=result.documents.observation,c=result.documents.prior_consumption;
 E("actual.current_provider_count",p.providers.length,203);E("actual.current_consumption_count",c.count,1146);
 E("actual.candidate_modules",o.qualification_candidates.map(x=>x.module),["P196.OriginalMotifScalarMinimumStockReset","P196.OriginalMotifScalarNonresetAnchor"]);
 E("actual.candidate_source_bytes",o.qualification_candidates.map(x=>x.object.bytes),[1728832,799464]);
 E("expected.derived",[p.providers.length+o.qualification_candidates.length,p.providers.reduce((n,x)=>n+x.object.bytes,0)+o.qualification_candidates.reduce((n,x)=>n+x.object.bytes,0),c.count],[205,116076432,1146]);
 E("actual.original_failed_history",o.qualification_candidates.map(x=>[x.original_object_member.admitted,x.old_failed_driver_credit,x.source_consumption_delta,x.source_recompilations]),[[false,0,0,0],[false,0,0,0]]);
 E("actual.original_source_origin",o.qualification_candidates.map(x=>x.original_run.run_id),[53265041620,53265041620]);
 E("actual.corrected_type_origin",o.qualification_candidates.map(x=>x.imported_type_original_run.run_id),[53271842169,53271842169]);
 for(const [i,x]of o.qualification_candidates.entries()){E("corrected_type.complete_contract."+i,x.corrected_type_contract.contract,map.documents.contract);E("corrected_type.complete_manifest."+i,x.corrected_type_contract.manifest,map.documents.manifest);T("already_consumed."+i,c.excluded_source_ids.includes(x.source.git_blob));T("not_in_existing203."+i,!p.providers.some(y=>y.source.git_blob===x.source.git_blob||y.module===x.module));}
 const required=[
 'const verified=checkHeldNative38Type1AdoptionInputs(input)',
 'const admitted=clone(o.qualification_candidates);',
 'const rows=clone(prior.providers).concat(admitted);',
 'must(equal(rows.slice(0,203),prior.providers)',
 'must(equal(rows.slice(203),o.qualification_candidates)',
 'const currentDocument={raw:D.prior_consumption.raw,pin:clone(D.prior_consumption.pin)};',
 'must(equal(textPin(currentDocument.raw),D.prior_consumption.pin)',
 'original_held_records_retained:clone(d.prior_adoption.held_source_objects)',
 'binary_full_readback:{prior203:clone(prior.binary_full_readback),held_native38_type1:D.member_readback.pin}',
 'for(const [key,value]of Object.entries(d.prior_adoption))if(key.endsWith("_history"))histories[key]=clone(value);',
 'documents:{adoption:adoptionDocument,current:currentDocument,providers:providersDocument}',
 'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}'
 ];
 for(const [i,s]of required.entries())T("builder.exact_invariant."+i,body.includes(s));
 E("builder.declaration_count",(source.match(/function buildHeldNative38Type1Adoption\(/g)||[]).length,1);
 T("builder.no_author_entry",!/^\s*buildHeldNative38Type1Adoption\s*\(/m.test(source));
 const lexical=source.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'/g,"");
 T("builder.no_network_or_process",!/\b(?:fetch|XMLHttpRequest|subprocess|spawn|exec|writeFile|create_blob|update_ref|observeHeldNative38Type1Original)\s*\(/.test(lexical));
 T("builder.no_tool_or_environment_access",!/\b(?:tools|process|Deno|Bun)\s*\./.test(lexical));
 T("builder.no_original_source_API_relabel",!/\bsource_API\s*:/.test(body));
 T("builder.zero_source_delta",body.includes('source_consumption_delta:0')&&body.includes('raw_bytes_unchanged:true'));
 E("map.exact_bound_inputs",[map.source,map.validator,map.bindings],[d.documents.source.pin,d.documents.validator.pin,d.documents.bindings.pin]);
 E("map.input_count",map.counts.whole_wrappers,33);E("map.input_bytes",map.counts.whole_bytes,Object.values(input.documents).reduce((n,x)=>n+x.pin.bytes,0));
 E("map.actual_entry",map.actual_root_entry,"buildHeldNative38Type1Adoption(input)");
 E("map.author_entry_count",map.actual_root_entry_author_calls,0);
 E("open_problem_scopes",[result.documents.prior_ratification.original196,result.documents.prior_ratification.unrestricted_all_N_DFA],["OPEN","OPEN"]);
 return {schema:"P196_HELD_NATIVE38_TYPE1_ADOPTER_PREPARATION_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,source:d.documents.source.pin,bindings:d.documents.bindings.pin,input_map:d.documents.input_map.pin,actual_input_wrappers:33,actual_input_bytes:map.counts.whole_bytes,actual_authority_before:{providers:203,current_exclusions:1146},expected_only_after_root_adoption:{providers:205,current_exclusions:1146,new_source_consumptions:0,total_object_bytes:116076432},execution:{pure_preflight_and_static_only:true,actual_adopter_invocations:0,observer_invocations:0,native_source_type_invocations:0,original_endpoints:0,refs:0}};
}