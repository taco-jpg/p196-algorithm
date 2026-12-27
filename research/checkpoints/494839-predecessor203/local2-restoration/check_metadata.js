function checkLive118Metadata(base,current,contract,projection,sourceTexts,metadata,result,locators,handoff,publication,inverse,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),peq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,...detail});if(!ok)throw Error(name);};
 ck("exact schema",current.schema===contract.restoration_schema);
 ck("exact status",current.status===contract.restoration_status);
 ck("ready remains false",current.ready===false);
 ck("exact contract scope",eq(current.scope,contract.scope));
 ck("two sources and25 originals",current.subjects.length===2&&current.foundation_bundle.selected.length+current.original_objects.length===25);
 ck("23 foundation and2 other originals",current.foundation_bundle.selected.length===23&&current.original_objects.length===2);
 ck("36 mandatory synthetic cases",current.required_synthetic_cases===36&&current.stage_needs.required_synthetic_cases===36);
 ck("base-only CP202",current.source_checkpoint===contract.source_checkpoint&&current.source_checkpoint_role==="BASE_ONLY"&&current.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED");
 for(const k of ["repository","official_success_authentication_basis","external","foundation_bundle","prior_official","limits","selected_official_modules","qualified_forward_original"])ck("unchanged entire "+k,eq(base[k],current[k]));
 for(const [i,r] of base.foundation_bundle.selected.entries())ck("unchanged foundation row "+r.module,eq(r,current.foundation_bundle.selected[i]));
 for(const [i,r] of base.original_objects.entries())ck("unchanged other original row "+r.module,eq(r,current.original_objects[i]));
 ck("one exact Late append",eq(current.original_objects[1],contract.appended_original_object));
 for(const [m,imps] of Object.entries(base.imports))ck("unchanged original source import list "+m,eq(imps,current.imports[m]));
 ck("27 import nodes",Object.keys(current.imports).length===27);
 ck("exact projection subjects",eq(current.subjects,projection.source_records));
 ck("exact projection imports",eq(current.imports,projection.imports));
 const graph=current.imports,seen=new Set(),visit=m=>{if(current.external.includes(m)||seen.has(m))return;ck("closed project import "+m,Array.isArray(graph[m]));seen.add(m);graph[m].forEach(visit);};
 current.subjects.forEach(s=>visit(s.module));ck("all27 nodes reachable",seen.size===27);
 const selected=new Set([...current.foundation_bundle.selected,...current.original_objects].map(r=>r.module));
 ck("all25 original rows reached",selected.size===25&&[...selected].every(m=>seen.has(m)));
 const order=new Map(current.subjects.map((s,i)=>[s.module,i])),allNames=[];
 for(const [i,s] of current.subjects.entries()){
  ck("exact immutable subject source "+i,peq(H.pin(sourceTexts[i].text),s.source)&&s.source.git_blob===contract.subjects[i].git_blob);
  const ns=sourceTexts[i].text.match(/^namespace ([^\s]+)$/m)[1];
  const raw=Array.from(sourceTexts[i].text.matchAll(/^#print axioms ([^\s]+)$/mg),m=>m[0]);
  const names=raw.map(x=>ns+"."+x.slice("#print axioms ".length));
  ck("exact subject imports "+i,eq(s.imports,Array.from(sourceTexts[i].text.matchAll(/^import ([^\s]+)$/mg),m=>m[1])));
  ck("exact original print spelling "+i,eq(raw,s.source_print_commands));
  ck("six fully qualified print names "+i,eq(names,s.axiom_commands));
  ck("planned print command expansion "+i,eq(names.map(n=>"#print axioms "+n),s.planned_fully_qualified_print_commands));
  ck("subject remains uninvoked "+i,s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED"&&s.current_verification_status==="NOT_INVOKED");
  for(const imp of s.imports)if(order.has(imp))ck("new-source topological order "+i,order.get(imp)<i);
  allNames.push(...names);
 }
 ck("six distinct prints",allNames.length===6&&new Set(allNames).size===6);
 ck("exact build order",eq(current.stage_needs.compile_order,current.subjects.map(s=>s.module)));
 ck("eight Late metadata files",Object.keys(contract.late_metadata_bindings).length===8);
 for(const [file,p] of Object.entries(contract.late_metadata_bindings)){
  ck("metadata present "+file,!!metadata[file]);
  ck("complete metadata pin "+file,peq(H.pin(metadata[file].text),p));
 }
 ck("unchanged full prior Late descriptor",eq(current.prior_late_verification,contract.prior_late_verification));
 ck("exact selected Late module",eq(current.selected_late_modules,contract.selected_late_modules));
 ck("exact Late metadata map",eq(current.late_metadata_bindings,contract.late_metadata_bindings));
 ck("original full subject matches RESULT",eq(contract.prior_late_verification.original_subject,result.subjects[0]));
 ck("original toolchain matches RESULT",eq(contract.prior_late_verification.toolchain,result.toolchain));
 const appended=current.original_objects[1],original=result.subjects[0],raw=locators.objects[0];
 ck("official original status",original.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 ck("original returncode0",original.execution.returncode===0);
 for(const [a,b] of [["source","source"],["object","object"],["original_execution","execution"],["printed_axioms","axioms"]])ck("Late exact "+a,eq(appended[a],original[b]));
 ck("Late locator source",eq(raw.source,original.source));
 ck("Late locator raw object",eq(raw.raw_object,original.object));
 ck("Late compressed identity",peq(appended.transport.pin,raw.compressed));
 ck("Late exact retained path",appended.transport.retained_path===raw.retained_path);
 ck("Late custody commit binding",appended.transport.retained_commit===handoff.commit&&handoff.commit===publication.commit&&publication.status==="PUBLISHED_EXACT_REFERENCE");
 ck("Late raw remains pending",raw.raw_decode_and_identity_verification==="PENDING_REQUIRED_BEFORE_INSTALL"&&current.prior_late_verification.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_REUSE");
 ck("no Ledger adoption",current.scope.ledger_adoption===false&&current.prior_late_verification.ledger_adoption===false);
 ck("no canonical acceptance",current.scope.canonical_acceptance===false&&current.prior_late_verification.canonical_acceptance===false);
 ck("Forward official status remains false",current.qualified_forward_original.official_acceptance===false&&current.qualified_forward_original.canonical_acceptance===false);
 ck("full prior history retained",eq(current.history.complete_previous_history,base.history));
 ck("old Late planning status retained",eq(current.history.previous_subjects,base.subjects));
 ck("old source packet retained",eq(current.history.previous_source_packet,base.source_packet));
 ck("old qualifications retained",eq(current.history.previous_qualification,base.qualification));
 ck("whole21-operation inverse",inverse.operation_count===21&&inverse.forward_exact&&inverse.reverse_exact);
 const f=JSON.parse(JSON.stringify(base));for(const o of inverse.operations){if(o.operation==="delete")delete f[o.key];else f[o.key]=o.after;}
 const r=JSON.parse(JSON.stringify(current));for(const o of [...inverse.operations].reverse()){if(o.operation==="add")delete r[o.key];else r[o.key]=o.before;}
 ck("whole forward reconstruction",eq(f,current));
 ck("whole inverse reconstruction",eq(r,base));
 for(const k of ["compiler_invocations","subject_invocations","controller_invocations","fixture_invocations","original_object_payload_reads","original_archive_opens","original_artifact_requests","transition_or_census_evaluations","host_probes","ref_actions"])ck("zero action "+k,current.execution[k]===0);
 for(const k of ["branch","workflow","owned_prefix"])ck("exact route "+k,current.stage_needs[k]===contract[k]);
 return{schema:"p196-live118-two-restoration-author-comparison-v1",status:"PASS_METADATA_ONLY_INDEPENDENT_PEER_PENDING",count:checks.length,checks,scope:current.scope,raw_object_action:"NONE_MANDATORY_PENDING_BEFORE_INSTALL",source_status:"TWO_SUBJECTS_NOT_INVOKED"};
}