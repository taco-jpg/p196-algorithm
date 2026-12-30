function reviewLightProjection(input,H){
 const checks=[],records=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name+(detail?": "+JSON.stringify(detail):""));};
 const canonical=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const r=input.readiness,si=input.sourceIndex,old=input.prior,iv=input.inverse,b=input.basis;
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function nsAt(t,pos){let ns="";for(const m of t.slice(0,pos).matchAll(/^(namespace|end)(?:\s+([A-Za-z0-9_.]+))?\s*$/gm)){if(m[1]==="namespace")ns=m[2];else ns="";}return ns;}
 const sourceHeaders=[];
 for(const s of r.subjects){
  const t=input.texts[s.pin.git_blob]?.text;ck("subject.fullpin."+s.module,typeof t==="string"&&pinEq(H.pin(t),s.pin));
  const im=[...t.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  const ps=[...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].startsWith("W20ScalarT240.")?m[1]:nsAt(t,m.index)+"."+m[1]);
  ck("subject.import_header."+s.module,eq(im,s.imports));ck("subject.graph_imports."+s.module,eq(im,r.imports[s.module]));
  ck("subject.print_header."+s.module,eq(ps,s.printed_declarations));ck("subject.index_identity."+s.module,eq(s,si.sources.find(z=>z.module===s.module)));
  ck("subject.not_promoted."+s.module,s.current_source_status==="NOT_INVOKED_IN_THIS_PROJECTED_SCOPE");
  sourceHeaders.push({module:s.module,pin:s.pin,imports:im,printed_declarations:ps,namespace_commands:[...t.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),prior_native_state:s.prior_native_state});
 }
 ck("scope.counts",r.subjects.length===33&&r.originals.length===153&&r.topological_order.length===186);
 ck("scope.prints",sourceHeaders.reduce((n,z)=>n+z.printed_declarations.length,0)===200);
 ck("scope.index_consistency",eq(si.sources,r.subjects)&&eq(si.imports,r.imports)&&eq(si.topological_order,r.topological_order)&&eq(si.external,r.external));
 ck("scope.ready_false",r.scope_frozen===false&&si.scope_frozen===false&&r.official_acceptance_inferred===false&&r.canonical_acceptance===false&&r.ledger_adoption===false);
 const subjectNames=new Set(r.subjects.map(s=>s.module)), originalNames=new Set(r.originals.map(s=>s.module));
 ck("scope.unique_disjoint",subjectNames.size===33&&originalNames.size===153&&[...subjectNames].every(m=>!originalNames.has(m)));
 const all=new Set([...subjectNames,...originalNames]),topo=new Map(r.topological_order.map((m,i)=>[m,i]));
 ck("scope.topology_exact_set",topo.size===186&&[...all].every(m=>topo.has(m)));
 for(const m of all){ck("graph.module_record."+m,Array.isArray(r.imports[m]));for(const d of r.imports[m]){ck("graph.closed."+m+"->"+d,all.has(d)||r.external.includes(d));if(all.has(d))ck("graph.order."+m+"->"+d,topo.get(d)<topo.get(m));}}
 const reached=new Set();function visit(m){if(reached.has(m)||!all.has(m))return;reached.add(m);for(const d of r.imports[m])visit(d);}visit(r.target);
 ck("graph.minimal_target_closure",reached.size===186&&[...all].every(m=>reached.has(m)));
 const foundation=new Map(b.prior_pool.foundation_bundle.selected.map(x=>[x.module,x]));
 const others=new Map([...b.prior_pool.original_objects,...b.forest7.original_objects].map(x=>[x.module,x]));
 for(const o of r.originals){
  const q=o.complete_retained_record;let original;
  if(o.kind==="FOUNDATION")original=foundation.get(o.module);
  else if(o.kind==="OTHER_RETAINED_ORIGINAL")original=others.get(o.module);
  if(o.kind!=="RECENT_ORIGINAL"){ck("original.full_retained_record."+o.module,!!original&&eq(q,original));records.push({kind:o.kind,module:o.module,current:q,basis:original});}
  const basisIm=b.prior_pool.imports[o.module]||b.forest7.imports[o.module];ck("original.exact_imports."+o.module,Array.isArray(basisIm)&&eq(r.imports[o.module],basisIm));
 }

 const recents=r.originals.filter(x=>x.kind==="RECENT_ORIGINAL");ck("original.forest7_count",recents.length===4);
 for(const o of recents){const q=o.complete_retained_record,loc=b.forest7_locators.objects.find(x=>x.module===o.module),res=input.forestResult.subjects.find(x=>x.module===o.module),sub=b.forest7.subjects.find(x=>x.module===o.module);
  ck("forest7.complete_locator."+o.module,!!loc&&!!res&&!!sub);
  ck("forest7.source."+o.module,eq(q.source,loc.source)&&eq(q.source,res.source)&&eq(q.source,sub.source));
  ck("forest7.object."+o.module,eq(q.object,loc.raw_object)&&eq(q.object,res.object));
  ck("forest7.execution."+o.module,eq(q.original_execution,loc.original_execution)&&eq(q.original_execution,res.execution)&&res.execution.returncode===0);
  ck("forest7.audit."+o.module,eq(q.printed_axioms,loc.printed_axioms)&&eq(q.printed_axioms,res.axioms));
  ck("forest7.toolchain."+o.module,eq(q.original_toolchain,input.forestResult.toolchain));
  ck("forest7.qualification."+o.module,q.qualification===loc.qualification&&q.qualification===res.status);
  const transport={...q.transport};delete transport.retained_commit;ck("forest7.transport."+o.module,eq(transport,loc.transport)&&q.transport.retained_commit===input.forestPublication.commit);
  ck("forest7.pending_raw."+o.module,q.raw_verification==="PENDING_BEFORE_INSTALL"&&q.transport.bounded_decode_and_raw_identity_check_required_before_installation===true&&loc.raw_identity_verified_by_intake===false);
  ck("forest7.history."+o.module,eq(q.historical_qualified_forward_preserved,input.forestResult.qualified_forward_original)&&q.canonical_acceptance===false&&q.ledger_adoption===false);
  ck("forest7.provenance."+o.module,pinEq(q.result,input.pins.forestResult)&&pinEq(q.authentication,input.pins.forestAuthentication)&&pinEq(q.publication,input.pins.forestPublication)&&pinEq(q.object_locators,r.original_metadata.forest7_locators));
  records.push({kind:"RECENT_ORIGINAL",module:o.module,current:q,original_process:res,locator:loc});
 }
 ck("foundation.count",r.originals.filter(x=>x.kind==="FOUNDATION").length===104);
 ck("older_other.count",r.originals.filter(x=>x.kind==="OTHER_RETAINED_ORIGINAL").length===45);
 ck("originals.whole_history_unchanged",eq(r.originals,old.originals));
 const gaps=r.subjects.filter(s=>s.original_native195_record);ck("gaps.count",gaps.length===3);
 for(const s of gaps){const original=b.native195_partial.records.find(z=>z.module===s.module);ck("gap.full_original."+s.module,eq(s.original_native195_record,original));ck("gap.excluded_from_originals."+s.module,!originalNames.has(s.module));ck("gap.unaccepted_status."+s.module,s.prior_native_state==="NATIVE195_ORIGINAL_PROCESS_PASS_GLOBAL_RECEIPTS_MISSING_NOT_ACCEPTED");records.push({kind:"QUALIFIED_PROCESS_SUCCESS_NOT_ACCEPTED",module:s.module,current:s,original});}
 ck("qualified_forward_exact",eq(r.qualified_forward_original,b.forest7.qualified_forward_original));
 ck("forward_not_promoted",r.qualified_forward_original.official_acceptance===false&&r.qualified_forward_original.canonical_acceptance===false&&r.qualified_forward_original.ledger_adoption===false);
 ck("global_receipts_missing",b.gap_assessment.missing_global_files.length===4&&b.native195_partial.no_original_global_final_result===true);
 const oldByModule=new Map(old.subjects.map(s=>[s.module,s]));for(const s of r.subjects){const z=oldByModule.get(s.module);if(z){ck("subject.history_state."+s.module,s.prior_native_state===z.prior_native_state);ck("subject.history_process."+s.module,eq(s.original_native195_record,z.original_native195_record));}}
 const scaffold=r.subjects.find(s=>s.module.endsWith("Terminal22ThirteenPrefixScaffold"));ck("old_failure_preserved",scaffold.prior_native_state==="PROOF_ONLY_SUCCESSOR_OF_DIAGNOSED_NATIVE195_SOURCE"&&scaffold.pin.git_blob==="027bcd10eb7e752fc25a4692a80526178a06b466");
 const active47=new Set(input.native47.subjects.map(s=>s.module));ck("active47.disjoint",[...subjectNames].every(m=>!active47.has(m))&&r.current_native47.source_overlap.length===0);
 let forward=JSON.parse(JSON.stringify(old));for(const o of iv.operations){ck("inverse.old_field."+o.key,Object.prototype.hasOwnProperty.call(forward,o.key)===o.existed_before&&(!o.existed_before||eq(forward[o.key],o.before)));if(o.existed_after)forward[o.key]=o.after;else delete forward[o.key];}
 ck("inverse.whole_forward",eq(forward,r));let reverse=JSON.parse(JSON.stringify(r));for(const o of [...iv.operations].reverse()){ck("inverse.current_field."+o.key,Object.prototype.hasOwnProperty.call(reverse,o.key)===o.existed_after&&(!o.existed_after||eq(reverse[o.key],o.after)));if(o.existed_before)reverse[o.key]=o.before;else delete reverse[o.key];}
 ck("inverse.whole_reverse",eq(reverse,old));
 ck("execution.zero",r.execution.native_invocations===0&&r.execution.raw_payload_reads===0&&r.execution.original_acquisitions===0);
 return{schema:"p196-independent-light-33-projection-comparison-v1",status:"PASS_UNFROZEN_SOURCE_ONLY",counts:{checks:checks.length,subjects:33,originals:153,foundation:104,older_other:45,forest7_recent:4,modules:186,prints:200,whole_metadata_inverse_fields:iv.operations.length,global_receipt_gaps:3},checks,subject_headers:sourceHeaders,complete_original_comparisons:records,graph:{target:r.target,imports:r.imports,topological_order:r.topological_order,external:r.external},whole_metadata_inverse:iv,qualifications:{qualified_forward:r.qualified_forward_original,native195_missing_global:b.gap_assessment.missing_global_files,forest7_raw_decode_pending:recents.map(x=>x.module),scaffold_diagnosed_prior_source:scaffold,current47:r.current_native47},no_execution:true};
}