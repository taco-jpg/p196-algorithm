
function packageNineAlias(s,d,I,A,H){
 const out=JSON.parse(JSON.stringify(s)),F=out.files,C=out.config;
 const put=(p,x)=>{const raw=typeof x==='string'?x:JSON.stringify(x,null,2)+'\n';F[p]={raw,pin:H.pinText(raw),existing:false};return F[p];};
 const alias=(p,x)=>{if(!x||!x.pin)throw Error('Missing exact metadata alias '+p);F[p]=JSON.parse(JSON.stringify(x));F[p].existing=true;};
 const desc=p=>({path:p,...F[p].pin});
 for(const [p,x] of Object.entries(A.sources))alias(p,x);
 put('validation/current_static_checks.json',A.current_checks);
 put('history/metadata_endpoint_selector_failure.json',A.selector_failure);
 put('history/metadata_endpoint_selector_resolution.json',A.selector_resolution);
 put('history/metadata_transport_declaration_incident.json',A.syntax_incident);
 put('history/stage2_metadata_constructor_before_selector_correction.js',A.old_constructor.raw);
 const controls=[
 'plan.json','requirements.json','accepted_imports.json','reference/accepted_source_inventory.json',
 'compile_source/harness/import_inventory.json','compile_source/harness/execution_inputs.json',
 'compile_source/harness/endpoint_plan.json','compile_source/first_compile_contract.json',
 'acceptance_contracts.json','dependency_binding.json','checkout_payload_index.json',
 'checkout_transport_contract.json','expected_official_protection_shape.json',
 'original_intake_contract.json','owned_decoder/binding_contract.json','owned_decoder/role_projection.json',
 'stdout_export_contract.json','metadata/first_attempt_budget.json','history/parent_source_inventory.json'
 ];
 for(const p of controls)alias('donor_inputs/'+p,d[p]);
 for(const [p,x] of Object.entries(A.donor_outer))alias('donor_inputs/'+p,x);
 put('metadata/retained_review_adoption.json',{
 schema:'p196.nine_alias.retained_review_adoption.v1',status:'RETAINED_WITHOUT_REPLAY',
 source:C.source,source_commit:C.source_commit,source_API:C.source_API,Root_readiness:C.Root_source_API,
 historical_original_Root_API:{commit:'7a10928f7c579df55f7c33e7c1bf3f3ccd623794',record:I.Root_API.pin,checks:42},
 readiness_author:{commit:'7a7fa395a21b37e2de6a34ba9cd2a25c5ffd2629',checks:122,outer_checks:77},
 donor:C.reviewed_donor,source_checks_replayed:0,operations_checks_replayed:0,
 dependent_source_and_object_records:['reference/PersistentPrefix_FULL_acceptance.json','reference/AdaptiveThird_FULL_acceptance.json'],
 historical_pending_claims_preserved:true,current_pending_dependencies:0,current_target_prior_attempts:0,
 all_prior_actual_scopes_remain_closed:true,new_subject_calls:0,P196:'UNRESOLVED'});
 put('metadata/current_construction_input_manifest.json',{
 schema:'p196.nine_alias.metadata_construction_inputs.v1',
 status:'EXACT_PINNED_DATA_AND_OPAQUE_SOURCE_TEXT_ONLY',
 source:desc('compile_source/'+C.name+'.lean.txt'),
 source_API:desc('compile_source/independent_source_API_review.json'),
 Root_readiness:desc('reference/current_Root_source_API_review.json'),
 current_inventory:desc('reference/current_thirty_module_inventory.json'),
 Prefix_FULL:desc('reference/PersistentPrefix_FULL_acceptance.json'),
 Adaptive_FULL:desc('reference/AdaptiveThird_FULL_acceptance.json'),
 parent_source_inventory:desc('history/parent_source_inventory.json'),
 donor:{...C.reviewed_donor,controls:controls.map(p=>({original_path:p,...desc('donor_inputs/'+p)})),
 manifest:desc('donor_inputs/source_manifest.json'),operations_request:desc('donor_inputs/review_request.json'),
 decoder_request:desc('donor_inputs/owned_decoder/review_request.json')},
 metadata_constructors:['construction/build_current_data.js','construction/derive_current_programs.js','construction/bind_current_plan.js','construction/package_current_metadata.js'],
 hash_helper:desc('construction/hash.js'),tree_helper:desc('construction/tree_identity.js'),
 subject_programs_evaluated:0,old_validators_replayed:0,ref_mutations:0});
 put('README.md',[
 '# NineAliasPrefixRefinement0001: inert first compile package','',
 'The exact 16,767-byte mathematical source is unchanged from its accepted source/API review. The current Root readiness record resolves the two formerly pending dependencies using genuine PersistentPrefix7545 and AdaptiveThird12036 FULL receipts and saved objects.',
 '',
 'The active dependency closure contains 15 accepted modules and the new target, with 30 source/object paths. Restoration binds 41 destination paths and 41 distinct payloads, compile protection binds 42 paths, and official replay protects 64 paths. Checkout carries 26 exact payload bodies totaling 2,042,373 bytes.',
 '',
 'One target compile is planned with a 120-second limit, followed by one same-produced-object kernel replay with a 120-second limit and one fresh imported five-endpoint axiom audit with a 60-second limit. All stages retain 8 GiB, one Lean thread, stack 262144 KiB, and fatal warnings. No import is recompiled.',
 '',
 'The five ordered endpoints are:','',...C.qualified_endpoints.map(x=>'- '+x),'',
 'The original source directory has 13 exact files. Historical dependency sources and retired search code are retained only as source custody. Active canonical dependencies come from current FULL records; the workflow sparse checkout includes the exact parent source prefix and both bootstrap aliases.',
 '',
 'The original independent source/API record and current Root readiness record are two distinct authorities. Their actual schemas, status fields, source selectors, and endpoint selectors are bound separately. Historical pending labels remain visible in the original records.',
 '',
 'Ten operational program records preserve exact forward and positional inverse derivatives from accepted Focused385 repair2 machinery: 151 edit operations and 201 substitutions, with the generic official helper unchanged. The 1,022 current static comparisons are saved once. The metadata endpoint-list selector incident and transport-declaration syntax incident are retained; neither evaluated a subject program.',
 '',
 'The 37-role producer/decoder contract retains 4 MiB per role, 16 MiB total exports, 64 MiB whole original UTF-8, and 3072-byte chunks. Future original intake requires complete raw custody before bounded two-header review, then Root-owned sole decoder invocation and all decoded raw custody before semantics.',
 '',
 'This packet is source preparation only. Actual tuples and receipts are null; target compiler, kernel, decoder, producer, original, archive, and ref calls are zero. Independent current operations/decoder review and Root reservation are required before activation. Source/API acceptance is not target proof acceptance. Numeric-to-typed correspondence and P196 remain unresolved.',''
 ].join('\n'));
 out.packaging={donor_controls:controls,construction_paths:Object.keys(A.sources),current_check_count:A.current_checks.passed,outer_check_location:'publication_readback companion',subject_calls:0};
 return out;
}
