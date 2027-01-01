function reviewCarryCopyInputs(input, identityOf) {
 const canonicalize=v=>Array.isArray(v)?v.map(canonicalize):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonicalize(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonicalize(a))===JSON.stringify(canonicalize(b));
 const checks=[];const ck=(label,value)=>{checks.push({label,passed:value===true});if(value!==true)throw Error(label);};
 const {providers:p,canonical:c,guard6:g,transport:t,registry,retiming,descriptor,original77,source_texts}=input;
 const specs=p.accepted_pairs;
 ck("selected10FromCanonical12",p.count===10&&specs.length===10&&c.provider_count===12&&c.providers.length===12);
 ck("canonicalRowsLiteral",eq(p.canonical_provider_records,c.providers));
 ck("noNewProviders",eq(p.compiled_proof_providers,[])&&eq(p.native_inline_providers,[])&&eq(p.donors,[]));
 ck("qualifiedAuthoritySchema",c.schema==="P196_ORIGINAL_CORRELATED_PREDECESSOR_CURRENT_PROVIDER_CATALOG_V1");
 ck("guard6Restoration",g.schema==="P196_ORIGINAL_GUARD6_FRESH_CACHE_V1"&&g.copied_dependency_count===17&&g.restored_rows.length===17);
 for(const k of ["dependency_compiler_invocations","restored_provider_compiler_invocations","quarantined_original_proof_recompilations","historical_registry_or_ledger_writes"])ck("guard6."+k,g[k]===0);
 ck("runtime",retiming.status==="strict compile, same-object replay, imported type and axiom audit passed"&&retiming.original_verified_checkpoint==="8ce9f686d30d0af455a120af59f16ee839d58f9a"&&retiming.lean===p.runtime.lean&&retiming.checker_binary_sha256===p.runtime.checker_sha256&&retiming.checker_supplied_toolchain===p.runtime.toolchain);
 const qualified=new Map();
 for(const e of c.original_qualified_receipts){ck("overlayHash."+e.identity.git_blob,eq(identityOf(e.full_text),e.identity));ck("overlayUnique."+e.identity.git_blob,!qualified.has(e.identity.git_blob));qualified.set(e.identity.git_blob,e);}
 ck("fourOverlays",qualified.size===4);
 ck("first8",p.original_first_eight_qualified_receipts.length===8);
 const seen=new Set(),edges=[];
 for(let i=0;i<10;i++){
  const s=specs[i],q=c.providers[i],tag=String(i+1)+":"+s.module;
  ck(tag+".canonicalIndex",s.canonical_provider_index===i+1);
  ck(tag+".canonicalTuple",q.module===s.module&&eq(q.source,s.source)&&eq(q.object,s.object)&&eq(q.imports,s.imports)&&q.status===s.canonical_status);
  ck(tag+".sourceText",eq(identityOf(source_texts[s.module]),s.source));
  ck(tag+".literalImports",eq([...source_texts[s.module].matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),s.imports));
  ck(tag+".unique",!seen.has(s.module));
  for(const m of s.imports){if(m.startsWith("P196.")){ck(tag+".topology:"+m,seen.has(m));edges.push({module:s.module,dependency:m});}else ck(tag+".StdOnly",m==="Std");}seen.add(s.module);
  let adopted;
  if(i<10){
   const rows=g.restored_rows.filter(r=>r.module===s.module);ck(tag+".restoredUnique",rows.length===1);
   const r=rows[0];ck(tag+".fullOriginalRow",eq(q.exact_current_evidence,r));
   ck(tag+".guard6Pin",eq(q.original_guard6_cache,p.authorities.original_guard6_cache));
   ck(tag+".restoredIdentity",r.status==="RESTORED_EXACT_PRIOR_FRESH_OBJECT"&&eq(r.source,s.source)&&eq(r.object,s.object));
   ck(tag+".zeroRestoration",r.source_compiler_invocations===0&&r.provider_compiler_invocations===0);
   ck(tag+".qualifiedPin",eq(r.member_pins.qualified_receipt,s.qualified_receipt));
   let entry;
   if(i<8){entry=p.original_first_eight_qualified_receipts[i];ck(tag+".first8Order",entry.module===s.module&&eq(entry.identity,s.qualified_receipt));}
   else{entry=qualified.get(s.qualified_receipt.git_blob);ck(tag+".overlayLiteral",eq(entry.identity,s.qualified_receipt)&&eq(q.qualification_overlay.identity,entry.identity)&&q.qualification_overlay.full_text===entry.full_text&&q.qualification_overlay.separate_official_object_checker===false);}
   ck(tag+".receiptHash",eq(identityOf(entry.full_text),entry.identity));adopted=JSON.parse(entry.full_text);
   const o=adopted.original;
   ck(tag+".receiptPASS",adopted.status==="PASS"&&adopted.usable_fresh_object===true&&adopted.module===s.module&&eq(adopted.source,s.source));
   ck(tag+".originalSourceObject",o.module===s.module&&eq(o.source,s.source)&&eq(o.candidate_object,s.object));
   ck(tag+".originalPASS",o.status==="PASS"&&o.exit_code===0&&o.adoptable_object===true);
   ck(tag+".historicalFlags",adopted.historical_object_reused===false&&adopted.historical_registry_or_ledger_writes===0);
   ck(tag+".originalInvocationMeaning",eq([o.original_invocations,o.new_guard_source_compiler_invocations,o.dependency_cache_compiler_invocations],i<8?[0,0,1]:[1,1,0]));
   if(i>=7){const a=adopted.imported_type_audit;ck(tag+".legacyImportedPASS",a.status==="PASS"&&a.exit_code===0);ck(tag+".legacyCheckerAndZeroRecompile",a.separate_official_object_checker===false&&a.accepted_provider_source_invocations===0&&a.original_subject_proof_recompilations===0);}
  }else if(i===10){
   const e=qualified.get(s.qualified_receipt.git_blob);adopted=JSON.parse(e.full_text);
   ck(tag+".overlayLiteral",eq(e.identity,s.qualified_receipt)&&eq(q.qualification_overlay.identity,e.identity)&&q.qualification_overlay.full_text===e.full_text&&q.qualification_overlay.separate_official_object_checker===false&&q.qualification_overlay.original_type_failure_preserved===true);
   ck(tag+".completeCurrent",eq(adopted,q.exact_current_evidence)&&eq(adopted,g.quarantined_object_qualification)&&eq(q.original_guard6_cache,p.authorities.original_guard6_cache));
   ck(tag+".sameObjectQualification",adopted.module===s.module&&eq(adopted.source,s.source)&&eq(adopted.object,s.object)&&adopted.status==="PASS"&&adopted.ready===true&&adopted.origin==="ORIGINAL_GUARD5_SAME_OBJECT");
   ck(tag+".historyUnchanged",adopted.historical_qualification_overwritten===false);
   for(const k of ["original_endpoint_requests","original_proof_recompilations","proof_source_compiler_invocations","provider_source_compiler_invocations"])ck(tag+"."+k,adopted[k]===0);
   const h=adopted.original_qualified_receipt,o=h.original,a=adopted.corrected_imported_type_audit;
   ck(tag+".oldRejectedRetained",h.status==="IMPORT_TYPE_AUDIT_REJECTED"&&h.usable_fresh_object===false&&h.imported_type_audit.status==="REJECTED"&&h.imported_type_audit.exit_code===1&&h.imported_type_audit.separate_official_object_checker===false);
   ck(tag+".originalCompilePASS",o.status==="PASS"&&o.exit_code===0&&eq(o.source,s.source)&&eq(o.candidate_object,s.object)&&eq([o.original_invocations,o.new_guard_source_compiler_invocations,o.dependency_cache_compiler_invocations],[1,1,0]));
   ck(tag+".correctedAuditPASS",a.status==="PASS"&&a.exit_code===0&&a.public_type_count===27&&a.source.git_blob==="16f7c74f234c0d12e58848006ecef05d0499733d");
   ck(tag+".correctedLegacyQualification",a.accepted_provider_source_invocations===0&&a.original_subject_proof_recompilations===0&&a.separate_official_object_checker===false);
  }else{
   const e=qualified.get(s.qualified_receipt.git_blob);adopted=JSON.parse(e.full_text);const o=adopted.original,a=adopted.imported_type_audit;
   ck(tag+".fullOriginalGuard8",eq(q.original_qualified_receipt,e)&&eq(e.identity,s.qualified_receipt)&&q.separate_official_object_checker===false);
   ck(tag+".qualifiedPASS",adopted.status==="PASS"&&adopted.usable_fresh_object===true&&adopted.module===s.module&&eq(adopted.source,s.source));
   ck(tag+".originalPASS",o.module===s.module&&eq(o.source,s.source)&&eq(o.candidate_object,s.object)&&o.status==="PASS"&&o.exit_code===0&&o.adoptable_object===true&&eq([o.original_invocations,o.new_guard_source_compiler_invocations,o.dependency_cache_compiler_invocations],[1,1,0]));
   ck(tag+".importedPASS",a.status==="PASS"&&a.exit_code===0&&a.public_type_count===24);
   ck(tag+".legacyChecker",a.accepted_provider_source_invocations===0&&a.original_subject_proof_recompilations===0&&a.separate_official_object_checker===false);
  }
  if(i===0)ck(tag+".boundedFoundation",s.transport.kind==="BOUNDED_ZLIB_GIT"&&s.transport.maximum_decoded_bytes===s.object.bytes+1);
  else ck(tag+".exactRawTransport",eq(s.transport,{kind:"RAW_GIT",payload:s.object}));
 }
 ck("closed11EdgeGraph",seen.size===10&&edges.length===11&&eq(edges,p.project_edges)&&eq(p.topological_order,specs.map(s=>s.module)));
 ck("requiredAll10",p.required_union===10&&p.unused_providers===0);
 ck("RootPortability",t.schema==="ROOT361_CURRENT_OBSERVER_BINARY_PORTABILITY_V1"&&t.status==="SIX_EXACT_ORIGINAL_OBJECTS_FULL_BINARY_READBACK_VERIFIED"&&t.attachment_commit==="bce97e6c9a7d888d32c918ff2c9f9e7cbe4c6379"&&t.rows.length===6&&t.total_raw_bytes===3303552&&t.native_processes===0&&t.source_rebuilds===0&&t.proof_replays===0);
 for(let i=0;i<4;i++){const s=specs[i+6],r=t.rows[i];ck("transport."+s.module,r.module===s.module&&eq(r.expected,s.object)&&eq(r.actual,s.object)&&r.full_exact===true&&r.ref===t.attachment_commit&&r.path==="research/checkpoints/ffba-left-tail-verified52/original-current-observer-provider-objects01/objects/"+s.module.replaceAll(".","/")+".olean");}
 const f=specs[0],tr=f.transport;
 ck("FoundationDescriptor",eq(tr.descriptor,p.authorities.foundation_carrier_descriptor)&&descriptor.schema==="p196-exact-zlib-object-carrier-v1"&&descriptor.algorithm==="zlib"&&eq(descriptor.object,f.object)&&eq(descriptor.compressed,tr.payload)&&descriptor.byte_verification==="ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED");
 ck("original77",original77.status==="ACTUAL_COMPLETE_ORIGINAL37_PARTITION_ADOPTED"&&original77.providers.length===77);
 for(const s of specs.slice(0,2)){
  ck("originalRuntimeTuple."+s.module,eq(registry[s.module].source,s.source)&&eq(registry[s.module].object,s.object)&&eq(registry[s.module].imports,s.imports)&&retiming.dependencies[s.module].source_sha256===s.source.sha256&&retiming.dependencies[s.module].object_sha256===s.object.sha256);
  const rr=original77.providers.filter(r=>r.module===s.module);ck("retainedUnique."+s.module,rr.length===1);const r=rr[0],c=r.retained_carrier;
  ck("retainedTuple."+s.module,r.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"&&eq(r.source,s.source)&&eq(r.object,s.object)&&eq(r.imports,s.imports)&&c.module===s.module&&eq(c.source,s.source)&&eq(c.object,s.object)&&eq(c.imports,s.imports));
  ck("retainedCarrier."+s.module,c.route===s.transport.kind&&eq(c.payload,s.transport.payload)&&r.source_compiler_invocations===0&&r.provider_compiler_invocations===0);
 }
 ck("FoundationRetainedDescriptor",eq(original77.providers.find(r=>r.module===f.module).retained_carrier.carrier_descriptor,tr.descriptor));
 return {checks,count:checks.length,failed:0};
}

function checkCarryCopyNegativeFixtures(input,review,identityOf){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const ms=[
 ["selectedCount11",x=>x.providers.count=11],
 ["currentDFAreplacedWithOld",x=>x.providers.accepted_pairs[6].source.git_blob="a5c788f968bbc0d3b77ac908a7276a69bf0a0727"],
 ["TablesChecksSubstituted",x=>x.providers.accepted_pairs[5].module="P196.Agent107FoldedTransducer.Agent107TransducerTablesChecks"],
 ["topologyReordered",x=>x.providers.accepted_pairs.reverse()],
 ["canonicalStatusPromoted",x=>x.providers.canonical_provider_records[0].status="FULL_NATIVE_RECHECKED"],
 ["restorationClaimedRecompile",x=>x.guard6.restored_rows.find(r=>r.module===x.providers.accepted_pairs[0].module).source_compiler_invocations=1],
 ["originalCacheReceiptChanged",x=>x.providers.original_first_eight_qualified_receipts[0].full_text+=" "],
 ["FoundationOverflowLimitRemoved",x=>x.providers.accepted_pairs[0].transport.maximum_decoded_bytes=x.providers.accepted_pairs[0].object.bytes],
 ["FoundationRawOversizeRoute",x=>x.providers.accepted_pairs[0].transport={kind:"RAW_GIT",payload:x.providers.accepted_pairs[0].object}],
 ["qualifiedCheckerUpgraded",x=>x.providers.canonical_provider_records[8].qualification_overlay.separate_official_object_checker=true],
 ["canonicalFiniteNFAHistoryErased",x=>x.providers.canonical_provider_records[10].qualification_overlay.original_type_failure_preserved=false],
 ["selectedNumericReceiptChanged",x=>x.canonical.original_qualified_receipts.find(e=>e.identity.git_blob===x.providers.accepted_pairs[8].qualified_receipt.git_blob).full_text+=" "],
 ["canonicalRecognizerCheckerUpgraded",x=>x.providers.canonical_provider_records[11].separate_official_object_checker=true],
 ["transportFullReadbackRemoved",x=>x.transport.rows[0].full_exact=false],
 ["transportWrongObject",x=>x.transport.rows[3].actual.git_blob="0".repeat(40)],
 ["transportWrongCommit",x=>x.transport.rows[2].ref="0".repeat(40)],
 ["transportInventedSourceReplay",x=>x.transport.proof_replays=1],
 ["sourceTextChanged",x=>x.source_texts[x.providers.accepted_pairs[3].module]+=" "],
 ["retimingRuntimeMismatch",x=>x.retiming.lean="4.18.0"],
 ["original77SourceMismatch",x=>x.original77.providers.find(p=>p.module===x.providers.accepted_pairs[0].module).source.git_blob="0".repeat(40)]
 ];
 return ms.map(([name,mutate])=>{const x=clone(input);mutate(x);let rejected=false,reason="";try{review(x,identityOf);}catch(e){rejected=true;reason=String(e.message);}if(!rejected)throw Error("Accepted negative "+name);return{name,rejected,reason};});
}
