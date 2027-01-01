function reviewGuard37Observer(I,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(n,a,b)=>ck(n,H.equal(a,b));
 const S=I.source,V=I.source_inverse,P=I.plan,A=I.API,C=I.control_API,M=I.manifest,U=I.authority;
 eq("complete source before pin",H.textPin(V.whole_before),V.parent);
 eq("complete source after pin",H.textPin(V.whole_after),V.current);
 ck("independent current source bytes",V.whole_after===S);
 let f=V.whole_before;
 for(let i=0;i<V.regions.length;i++){const r=V.regions[i];ck("source forward "+i,f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
 ck("complete source forward",f===S);
 let b=S;
 for(let i=V.regions.length-1;i>=0;i--){const r=V.regions[i];ck("source reverse "+i,b.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);}
 ck("complete source reverse",b===V.whole_before);ck("exact27 source regions",V.regions.length===27);
 for(const [label,inv,raw] of [["plan",I.plan_inverse,I.plan_raw],["schema",I.schema_inverse,I.schema_raw]]){
  eq(label+" complete before pin",H.textPin(inv.whole_before_utf8),inv.before);
  eq(label+" complete after pin",H.textPin(inv.whole_after_utf8),inv.after);
  ck(label+" independently read whole after",inv.whole_after_utf8===raw);
  const old=JSON.parse(inv.whole_before_utf8),cur=JSON.parse(raw),x=JSON.parse(inv.whole_before_utf8),seen=new Set();
  for(const [i,r] of inv.fields.entries()){ck(label+" field exact top-level "+i,r.path.length===1&&!seen.has(r.path[0]));const k=r.path[0];seen.add(k);ck(label+" before presence "+k,Object.prototype.hasOwnProperty.call(x,k)===r.before_present);if(r.before_present)eq(label+" before value "+k,x[k],r.before);if(r.after_present)x[k]=r.after;else delete x[k];}
  eq(label+" all-field forward",x,cur);
  for(const r of [...inv.fields].reverse()){const k=r.path[0];ck(label+" reverse presence "+k,Object.prototype.hasOwnProperty.call(x,k)===r.after_present);if(r.after_present)eq(label+" after value "+k,x[k],r.after);if(r.before_present)x[k]=r.before;else delete x[k];}
  eq(label+" all-field reverse",x,old);
  for(const k of Object.keys(old))if(!seen.has(k))eq(label+" inherited literal "+k,old[k],cur[k]);
 }
 eq("current source API",A.subject.source,H.textPin(S));eq("current plan API",A.subject.expected_plan,H.textPin(I.plan_raw));eq("current schema API",A.subject.input_schema,H.textPin(I.schema_raw));
 eq("final schema plan",I.schema.expected_plan,H.textPin(I.plan_raw));eq("final schema source",I.schema.current_source,H.textPin(S));
 ck("immutable plan pin in source",S.includes(JSON.stringify(H.textPin(I.plan_raw))));
 try{new Function(S+";return observeOriginalGuard37;");ck("source JavaScript syntax only",true);}catch(e){ck("source JavaScript syntax only",false);}
 eq("exact current frozen controls",P.frozen,{controller:C.artifacts.controller,authority:C.artifacts.authority,workflow:C.artifacts.workflow});
 for(const k of ["manifest","selection","interface"])eq("plan current "+k,P[k],k==="interface"?C.interface:C.artifacts[k]);
 eq("plan exact native counts",P.counts,M.counts);eq("authority exact native counts",P.counts,U.counts);
 eq("current owner graph",P.current37_source_owner.graph,I.owner_graph_pin);eq("current owner targets",P.current37_source_owner.targets,I.owner_targets_pin);eq("current owner overlay",P.current37_source_owner.owner,I.owner_overlay_pin);
 eq("current owner canonical API",P.current_control_review.API,I.control_API_pin);
 eq("current owner freeze",P.current_control_review.freeze,I.freeze_pin);
 eq("current962",P.current_consumption_context,I.current962_pin);
 eq("current manifest962",M.current_consumption_context,I.current962_pin);eq("current authority962",U.current_consumption_context,I.current962_pin);
 eq("manifest current36 snapshot",P.guard36_consumption_snapshot,M.guard36_consumption_snapshot);eq("authority current36 snapshot",P.guard36_consumption_snapshot,U.guard36_consumption_snapshot);
 for(const [label,o] of [["manifest",M],["authority",U]])eq(label+" original36 manifest",o.historical_original36_manifest,P.historical_original36_manifest);
 ck("native historical36 field exact source join",S.includes("historical_original36_manifest:P.historical_original36_manifest")&&S.includes("m.historical_original36_manifest,P.historical_original36_manifest")&&S.includes("authority.historical_original36_manifest,P.historical_original36_manifest"));
 ck("18 complete current targets",P.targets.length===18&&I.targets.length===18);
 for(let i=0;i<P.targets.length;i++){const x=P.targets[i],r=I.targets[i];eq("target "+i+" module",x.module,r.module);eq("target "+i+" source",x.source,r.source);eq("target "+i+" driver",x.driver.source,r.driver);eq("target "+i+" imports",x.imports,r.imports);eq("target "+i+" source API",x.source_api,r.API);eq("target "+i+" closed peer",x.closed_source_peer,r.peer);eq("target "+i+" source audits",x.ordered_audits,r.ordered_audits);eq("target "+i+" driver audits",x.driver.audits,r.ordered_audits);}
 ck("70 current public types",P.targets.reduce((n,x)=>n+x.driver.public_type_count,0)===70);
 ck("57 current audits",P.targets.reduce((n,x)=>n+x.ordered_audits.length,0)===57);
 ck("222415 source bytes",P.targets.reduce((n,x)=>n+x.source.bytes,0)===222415);
 ck("93577 driver bytes",P.targets.reduce((n,x)=>n+x.driver.source.bytes,0)===93577);
 ck("current providers59 and bytes38932776",P.counts.restored_qualified_objects===59&&P.counts.restored_object_bytes===38932776);
 ck("962 exclusions exact count",P.current_inputs_verified.excluded_source_count===962);
 ck("sole uppercase adapter index15",P.declaration_schema_adapters.length===1&&P.declaration_schema_adapters[0].target_index===15&&P.declaration_schema_adapters[0].public_predicate==="VISIBILITY_PUBLIC_UPPERCASE"&&P.declaration_schema_adapters[0].no_default_visibility===true);
 ck("historical35 original19 identities",P.historical_guard35_pre_entry_failure.unentered_selected_sources.length===19);
 eq("historical35 original960",P.historical_guard35_pre_entry_failure.current_consumption_context,I.historical960_pin);
 eq("current59 authority",I.actual59.adoption,I.adoption36_pin);
 ck("current59 table count",I.actual59.providers.length===59);
 const ad=P.adopted_guard36;ck("one separately copied original36 provider",ad.providers.length===1);
 ck("original36 original types5 audits4 zero credit",ad.original_public_types===5&&ad.original_ordered_audits===4&&ad.new_type_or_audit_credit===0);
 eq("original36 observation",ad.observation,I.observation36_pin);
 eq("original36 descriptor",ad.descriptor,A.added_original36.descriptor);eq("original36 helper",ad.helper,A.added_original36.helper);
 eq("original36 closed copy peer",P.original36_copy_qualification.component_peer,A.added_original36.closed_component_peer);
 const region=V.regions.find(r=>r.label==="insert one exact original36 copy reader");const reader=region.after.slice(0,-region.before.length-2);
 eq("added reader unchanged from focused cases",H.textPin(reader),A.preservation.added_reader);
 ck("zero old replay",P.zero_replay_policy.old_source_or_type_replays===0&&P.zero_replay_policy.old_original_endpoint_requests===0&&P.zero_replay_policy.old_archive_downloads===0&&P.zero_replay_policy.automatic_retry_allowed===false);
 ck("actual observer not invoked by review",I.actual_observer_invocations===0);
 return{schema:"P196_ROOT_FINAL_GUARD37_OBSERVER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(r=>!r.pass),execution:{actual_observer:0,native_or_provider_or_type:0,original_endpoint:0,ref:0}};
}