async function reproduceCount3InverseFibrePreparation(context,getText,identityOf) {
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const full={},obj={};for(const[k,p]of Object.entries(context.pins)){const t=await getText(p);if(typeof t!=="string"||!eq(identityOf(t),p))throw Error("Complete immutable text differs "+k);full[k]=t;try{obj[k]=JSON.parse(t);}catch{obj[k]=t;}}
 if(!eq(context.pins.providers,obj.base_manifest.provider_catalog))throw Error("Literal inherited provider identity differs");
 const render=Function(full.renderer+";return renderOriginal196Count3InverseFibreAuthority;")(),typed=Function(full.typed_checker+";return checkCount3InverseFibreTypedAuthority;")();
 const fixtures=typed(obj.manifest,obj.catalog,obj.providers,render,identityOf);if(!eq(fixtures,obj.typed_fixtures))throw Error("Typed fixture reproduction differs");
 const coreInput={base:full.base_controller,base_identity:context.pins.base_controller,current:full.controller,delta:obj.delta,config:context.config,base_catalog:obj.base_catalog,catalog:obj.catalog,base_provider_text:full.providers,provider_text:full.providers,manifest:obj.manifest,budget:obj.budget,graph:obj.graph,renderer:full.renderer,templates:obj.templates,fixtures,expected_source_rows:[obj.count3_slot.source,obj.generic_row]};
 const core=Function(full.core_checker+";return checkCount3InverseFibreCore;")()(coreInput,identityOf);
 if(!eq(core,obj.core_checks))throw Error("Core reproduction differs");
 const legacyInput={providers:obj.providers,minimal_catalog:obj.minimal_catalog,current11:obj.current11,authorities:Object.fromEntries(Object.keys(obj.providers.authorities).map(k=>[k,{identity:context.pins["authority_"+k],full_text:full["authority_"+k]}]))};
 const legacy=Function(full.legacy_checker+";return checkImage449LegacyTwo;")()(legacyInput,identityOf);
 if(!eq(legacy,obj.legacy_checks))throw Error("Legacy qualification reproduction differs");
 const raw=n=>{const m=new RegExp(n+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)").exec(full.controller);if(!m)throw Error("Missing literal constant "+n);return JSON.parse(m[1]);};
 const factorInput={provider:raw("FACTOR_PROVIDER"),evidence:obj.providers.accepted_factor_evidence,evidence_pins:raw("FACTOR_EVIDENCE_PINS"),runtime:obj.providers.runtime,manifest_runtime:obj.manifest.runtime,standard_object_catalog:obj.manifest.standard_object_catalog,transport_controller:raw("FACTOR_TRANSPORT_CONTROLLER")};
 const factorCheck=Function(full.factor_checker+";return checkAcceptedCarryFactor;")(),factor=factorCheck(factorInput,identityOf);
 if(!eq(factor,obj.factor_checks))throw Error("Factor qualification reproduction differs");
 const neg=Function(full.factor_negative_checker+";return checkCarryFactorNegatives;")()(factorInput,factorCheck,identityOf);
 if(!eq(neg,obj.factor_negatives))throw Error("Factor semantic negatives differ");
 const rel=obj.envelope_relation;
 if(!eq(identityOf(full.base_manifest),rel.manifest.before)||!eq(identityOf(full.manifest),rel.manifest.after))throw Error("Envelope manifest identities differ");
 const reverse=JSON.parse(full.manifest);
 for(const c of rel.manifest.changed_leaf_fields.slice().reverse()){const keys=c.path.slice(1).split("/");let v=reverse;for(const k of keys.slice(0,-1))v=v[k];const last=keys.at(-1);if(!eq(v[last],c.after))throw Error("Manifest inverse stage differs "+c.path);if(c.before&&c.before.ABSENT===true&&Object.keys(c.before).length===1)delete v[last];else v[last]=c.before;}
 if(!eq(reverse,obj.base_manifest)||identityOf(JSON.stringify(reverse,null,2)+"\n").git_blob!==context.pins.base_manifest.git_blob)throw Error("Complete manifest inverse differs");
 const totals={core_comparisons:core.count,legacy_comparisons:legacy.count,factor_comparisons:factor.count,total_comparisons:core.count+legacy.count+factor.count,typed_negatives:fixtures.negative.length,factor_negatives:neg.negative_count,total_negatives:fixtures.negative.length+neg.negative_count,binding_fields:fixtures.positive_binding_field_counts,admission_fields:fixtures.admission_field_names.length};
 if(!eq(totals,context.expected))throw Error("Expected totals differ");
 return {schema:"ORIGINAL196_COUNT3_INVERSE_FIBRE_REPRODUCTION_RESULT_V1",status:"ALL_STATIC_CHECKS_REPRODUCED",input_texts:Object.keys(full).length,...totals,exact_controller_forward_inverse:true,exact_manifest_inverse:true,typed_and_semantic_negatives_all_rejected:true,native_processes:0,source_entries:0,binary_acquisitions:0,original_log_endpoint_reads:0,ref_mutations:0};
}