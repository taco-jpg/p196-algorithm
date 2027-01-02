function checkEvenZeroTwoCurrent27CopyProjection(I,H,U) {
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(name,v)=>checks.push({name,passed:v===true});
 const p=JSON.parse(I.providers.text),p32=JSON.parse(I.original32_catalog.text),old=JSON.parse(I.bad_catalog.text),bm=JSON.parse(I.bad_manifest.text),union=JSON.parse(I.union.text);
 for(const[k,r]of Object.entries(I))if(r&&typeof r.text==="string"&&r.identity)ck("identity/"+k,eq(H(r.text),r.identity));
 const all32=[...p32.accepted_pairs,...p32.compiled_proof_providers],rows=[...p.accepted_pairs,...p.compiled_proof_providers],old24=[...old.accepted_pairs,...old.compiled_proof_providers];
 const retained=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,24,25,26,27,28,29,30,31];
 ck("original32-complete",p32.count===32&&all32.length===32);
 ck("Bad-original24-complete",old.count===24&&old24.length===24&&old.compiled_proof_providers.length===12);
 ck("new27-exact-count",p.count===27&&p.required_union===18&&p.unused_providers===9&&rows.length===27&&p.accepted_pairs.length===12);
 ck("new27-native-donors",eq(p.donors,[])&&eq(p.native_inline_providers,[]));
 ck("Bad-root-reviewed-basis",eq(bm.provider_catalog,I.bad_catalog.identity)&&eq(bm.controller_identity,I.bad_controller.identity)&&bm.review_evidence.current_distinct_control_review.status==="CLOSED_DISTINCT_ROOT_CONTROL_REVIEW");
 ck("canonical12-literal",eq(p.accepted_pairs,p32.accepted_pairs)&&eq(p.accepted_pairs,old.accepted_pairs));
 retained.forEach((n,i)=>ck("selected-literal-row/"+(i+1),eq(rows[i],all32[n-1])));
 ck("Bad-complete-row-literal",eq(rows[26],old24[23]));
 for(const r of old24.slice(0,23)){const q=all32.find(x=>x.module===r.module);ck("historical-Bad-prerequisite/"+r.module,!!q&&["module","source","object","imports","transport"].every(k=>eq(r[k],q[k])));}
 ck("historical23-module-set",new Set(old24.slice(0,23).map(x=>x.module)).size===23);
 ck("new27-union-counts",union.count===27&&union.required_union===18&&union.unused_providers===9&&eq(union.retained_original32_indices,retained));
 ck("new27-union-complete-rows",eq(union.ordered_owners,rows.map(r=>Object.fromEntries(["module","source","object","imports"].map(k=>[k,r[k]])))));
 const available=new Set(),edges=[];let ordered=true;
 for(const r of rows){if(available.has(r.module))ordered=false;for(const d of r.imports)if(d.startsWith("P196.")){if(!available.has(d))ordered=false;edges.push({module:r.module,dependency:d});}else if(d!=="Std")ordered=false;available.add(r.module);}
 ck("new27-topological-closure",ordered&&available.size===27&&edges.length===33&&eq(edges,p.project_edges));
 ck("new27-ordered-modules",eq(p.topological_order,rows.map(r=>r.module)));
 ck("new27-byte-totals",p.source_bytes===rows.reduce((n,r)=>n+r.source.bytes,0)&&p.object_bytes===rows.reduce((n,r)=>n+r.object.bytes,0));
 const donor=U.pythonFunctionSpans(I.bad_controller.text),current=U.pythonFunctionSpans(I.current_controller.text),basis=U.pythonFunctionSpans(I.current28_controller.text);
 const rebind=s=>s.replace(/\bPROVIDERS\b/g,"BAD_ORIGINAL24_AUTHORITY_CATALOG").replace(/\bCOMPILED_PROVIDER_SPECS\b/g,"BAD_ORIGINAL24_SPECS");
 ck("original-helper-only-historical-rebinding",I.original_helper.text===rebind(donor.validate_bad_singleton_original_pass.text));
 ck("physical-helper-only-historical-rebinding",I.physical_helper.text===rebind(donor.validate_bad_singleton_physical_copy.text));
 ck("assembled-original-helper",current.validate_bad_singleton_original_pass.text===I.original_helper.text);
 ck("assembled-physical-helper",current.validate_bad_singleton_physical_copy.text===I.physical_helper.text);
 ck("original32-qualifier-literal",current.validate_original32_copy_authority.text===basis.validate_original32_copy_authority.text);
 ck("literal-Part02-prerequisite",current.validate_part02_original_pass.text===basis.validate_part02_original_pass.text);
 ck("selector-current-globals",current.validate_legacy_copy_catalog.text.includes("global BAD_ORIGINAL24_AUTHORITY_CATALOG, BAD_ORIGINAL24_SPECS")&&current.validate_legacy_copy_catalog.text.includes('BAD_ORIGINAL24_SPECS = BAD_ORIGINAL24_AUTHORITY_CATALOG["compiled_proof_providers"]'));
 const body=current.validate_legacy_copy_catalog.text,positions=["available = validate_original32_copy_authority()","BAD_ORIGINAL24_SPECS =","original = validate_bad_singleton_original_pass()","validate_bad_singleton_physical_copy(original)","if BAD_COPY_VALIDATED is not True or BAD_PHYSICAL_VALIDATED is not True:","return ordered"].map(x=>body.indexOf(x));
 ck("selector-call-order-and-both-flags",positions.every(x=>x>=0)&&positions.every((x,i)=>i===0||x>positions[i-1]));
 ck("selector-no-cap-call",!body.includes("validate_cap_original_pass(")&&!body.includes("validate_cap_physical_copy("));
 ck("hydrate-only-selected27",current.hydrate_providers.text.includes("enumerate(CURRENT27_PROVIDER_SPECS, 1)")&&current.hydrate_providers.text.includes("len(PROVIDER_PINS) != 27 or len(INITIAL_PROVIDER_MODULES) != 27"));
 ck("physical-byte-guard-literal",I.physical_helper.text.includes('checked(raw, p["object"], "Same original accepted Bad object")')&&I.physical_helper.text.includes('not decoder.unused_data and not decoder.unconsumed_tail'));
 ck("historical-rejection-preserved",rows[26].original_controller_status==="IMPORTED_AXIOM_AUDIT_REJECTED"&&rows[26].original_receipt_unchanged===true&&rows[26].qualified_receipt.git_blob==="c6cf8203e96d6f2c70cdccdd25bb90aa5c28f020"&&rows[26].root_adoption.git_blob==="f76a6d38d8b55514fe9e2788aade70dcf40ee5ad");
 ck("historical-owner-not-live",I.original_helper.text.includes('om["owner_anchor"] == 8302706624')&&I.current_controller.text.includes("OWNER_ANCHOR = 8308936759"));
 return {schema:"P196_EVEN_ZERO_TWO_CURRENT27_COPY_CALLER_PROJECTION_CHECKS_V1",checks,total:checks.length,passed:checks.filter(x=>x.passed).length,failures:checks.filter(x=>!x.passed),scope:"Exact metadata rows, inherited helper bodies and actual assembled Python call-path text. Python/native and object payload processing remain unexecuted."};
}
