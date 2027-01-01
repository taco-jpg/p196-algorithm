function checkObserver37(X,H){
 const rows=[];const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(label,a,b)=>rows.push({label,pass:canon(a)===canon(b)}),ok=(label,v)=>eq(label,!!v,true);
 const data=k=>JSON.parse(X.raw[k]);
 for(const [k,s]of Object.entries(X.raw))eq("whole immutable UTF8 "+k,H.textPin(s),X.pins[k]);
 const P=data("plan"),O=data("parent_plan"),S=data("schema"),M=data("manifest"),A=data("authority"),T=data("root_targets"),D=data("saved59_descriptor"),R=data("source_inverse"),I=data("plan_inverse"),SI=data("schema_inverse");
 const src=X.raw.source,old=X.raw.parent_source;
 eq("immutable embedded plan pin",JSON.parse(src.match(/ const pp=(\{[^\n]+\});/)[1]),X.pins.plan);
 eq("frozen exact plan",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 eq("current manifest pin",P.manifest,X.pins.manifest);eq("current selection pin",P.selection,X.pins.selection);eq("current interface pin",P.interface,X.pins.interface);
 for(const k of ["controller","authority","workflow"])eq("current frozen "+k,P.frozen[k],X.pins[k]);
 eq("native manifest exact counts",P.counts,M.counts);eq("native authority counts",A.counts,M.counts);
 eq("exact current59/18/70/57/962",[P.counts.restored_qualified_objects,P.targets.length,P.counts.new_public_types,P.counts.total_source_ordered_axioms,P.current_inputs_verified.excluded_source_count],[59,18,70,57,962]);
 eq("canonical control API",P.current_control_review.API,X.pins.native_API);
 eq("current snapshot full eight fields",Object.keys(M.guard36_consumption_snapshot).sort(),Object.keys(D.authorities).sort());
 for(const k of Object.keys(D.authorities)){eq("all-eight manifest snapshot "+k,M.guard36_consumption_snapshot[k],D.authorities[k]);eq("all-eight authority snapshot "+k,A.guard36_consumption_snapshot[k],D.authorities[k]);eq("all-eight plan snapshot "+k,P.guard36_consumption_snapshot[k],D.authorities[k]);}
 eq("historical original36 manifest",P.historical_original36_manifest,P.adopted_guard36.original_manifest);
 eq("native historical original36 anchor",M.historical_original36_manifest,P.historical_original36_manifest);eq("authority historical anchor",A.historical_original36_manifest,P.historical_original36_manifest);
 for(const k of ["providers","prior_descriptor","restoration_helper","prior_carrier_catalog","prior_catalogue_metadata","foundation_carrier","foundation_relation","zero_replay_policy","prior_authority_inputs","guard23_snapshot","normalize_saved_qualification","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25","guard26_consumption_snapshot","adopted_guard26","guard27_consumption_snapshot","adopted_guard27","guard28_consumption_snapshot","adopted_guard28","saved_affine_snapshot","saved_affine","guard29_consumption_snapshot","guard30_consumption_snapshot","adopted_guard30","guard31_consumption_snapshot","adopted_guard31","guard32_consumption_snapshot","adopted_guard32","guard33_consumption_snapshot","guard34_consumption_snapshot","adopted_guard34","guard35_pre_entry_snapshot"])eq("literal inherited plan "+k,P[k],O[k]);
 let f=old;for(const [i,r]of R.regions.entries()){eq("whole source forward"+i,f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}eq("whole source forward",f,src);
 for(const [i,r]of [...R.regions].reverse().entries()){eq("whole source reverse"+i,f.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}eq("whole source reverse",f,old);
 eq("source inverse whole parent",R.whole_before,old);eq("source inverse whole current",R.whole_after,src);
 for(const [label,V,parent,current]of [["plan",I,O,P],["schema",SI,data("parent_schema"),S]]){
  let a=JSON.parse(V.whole_before_utf8);for(const r of V.fields){eq(label+" inverse before "+r.path[0],Object.prototype.hasOwnProperty.call(a,r.path[0])?a[r.path[0]]:null,r.before);if(r.after_present)a[r.path[0]]=r.after;else delete a[r.path[0]];}eq(label+" full forward fields",a,current);
  let b=JSON.parse(V.whole_after_utf8);for(const r of [...V.fields].reverse()){if(r.before_present)b[r.path[0]]=r.before;else delete b[r.path[0]];}eq(label+" full reverse fields",b,parent);
 }
 const block=(s,start,end)=>s.slice(s.indexOf(start),s.indexOf(end,s.indexOf(start)));
 eq("all inherited58 readers literal",block(src," const rt=await json(","\n\n"+X.raw.added_reader),block(old," const rt=await json(","\n\n const savedRestored="));
 eq("added36 reader is exact tested block",src.slice(src.indexOf(X.raw.added_reader),src.indexOf(X.raw.added_reader)+X.raw.added_reader.length),X.raw.added_reader);
 const gateStart=" const savedRestored=[...restored];",gateEnd=' if(!complete)';
 const po=old.indexOf(gateStart),pc=src.indexOf(gateStart),eo=old.indexOf(gateEnd,po),ec=src.indexOf(gateEnd,pc);
 ok("complete source/type block boundaries",po>=0&&pc>=0&&eo>po&&ec>pc);
 eq("whole source/type/disposition gate literal",src.slice(pc,ec),old.slice(po,eo).replaceAll("p196-original-guard36-","p196-original-guard37-").replaceAll("ORIGINAL_GUARD36_SOURCE_BUILD","ORIGINAL_GUARD37_SOURCE_BUILD"));
 eq("pure byte/hash utilities literal",src.slice(0,src.indexOf("async function observeOriginalGuard37")),old.slice(0,old.indexOf("async function observeOriginalGuard36")));
 const st=src.indexOf(' eq("Actual current input verification",iv,{')+' eq("Actual current input verification",iv,'.length,en=src.indexOf('});',st)+1;
 const expected=Function("P","m","return ("+src.slice(st,en)+");")(P,M);
 const native=X.raw.validate.slice(X.raw.validate.indexOf('save(OUT/"INPUTS_VERIFIED.json",{'));const nativeBlock=native.slice(0,native.indexOf("})")+2),actual={};
 for(const match of nativeBlock.matchAll(/"([^"]+)":(m\["([^"]+)"\]|"([^"]*)"|\d+)/g))actual[match[1]]=match[3]?M[match[3]]:match[4]!==undefined?match[4]:Number(match[2]);
 eq("all native INPUTS_VERIFIED fields exact",expected,actual);eq("INPUTS_VERIFIED field count",Object.keys(expected).length,Object.keys(actual).length);
 eq("historical35 unchanged original19 rows",P.historical_guard35_pre_entry_failure.unentered_selected_sources.length,19);
 eq("historical35 exact old960 context",P.historical_guard35_pre_entry_failure.current_consumption_context,O.current_consumption_context);
 eq("historical35 complete identities",P.historical_guard35_pre_entry_failure.unentered_selected_sources,O.targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver.source,status:"NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"})));
 eq("current excluded context",P.current_consumption_context,X.pins.context);
 const C=data("context"),PC=data("prior_context");eq("current962 count",C.excluded_source_ids.length,962);eq("current962 exact appended history",C.excluded_source_ids,PC.excluded_source_ids.concat(P.adopted_guard36.original_partition.consumed.map(x=>x.source.git_blob)));
 for(let i=0;i<P.targets.length;i++){
  const p=P.targets[i],m=M.build_order[i],r=T[i],d=H.textPin(canon(m));
  for(const [label,a,b]of [["source",p.source,r.source],["driver",p.driver.source,r.driver],["module",p.module,m.module],["imports",p.imports,m.imports],["ordered audits",p.ordered_audits,m.audits],["whole native target",p.whole_target_digest,{sha256:d.sha256,bytes:d.bytes}],["API",p.source_api,r.API],["peer",p.closed_source_peer,r.peer]])eq("current target"+i+" "+label,a,b);
 }
 eq("source byte count",P.targets.reduce((n,t)=>n+t.source.bytes,0),222415);eq("driver byte count",P.targets.reduce((n,t)=>n+t.driver.source.bytes,0),93577);
 eq("complete full types",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),70);eq("ordered audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),57);
 eq("one current strict uppercase adapter",P.declaration_schema_adapters.map(x=>[x.target_index,x.module,x.public_predicate]),[[15,"P196.CarrySwitchOriginalActualFirstReserveLoss","VISIBILITY_PUBLIC_UPPERCASE"]]);
 eq("native strict uppercase selector",M.build_order[15].type_authority.public_predicate,"VISIBILITY_PUBLIC_UPPERCASE");
 eq("same original36 descriptor",P.adopted_guard36.descriptor,X.pins.saved59_descriptor);eq("same original36 helper",P.adopted_guard36.helper,X.pins.saved59_helper);
 eq("same six emitted authorities",Object.keys(P.adopted_guard36.authorities).sort(),["adoption","batch","cache","custody","inventory","runtime"].sort());
 eq("expected new36 result exact",P.adopted_guard36.expected_result,data("expected_copy_result"));
 eq("same component peer",P.original36_copy_qualification.component_peer,X.pins.component_peer);
 eq("same one fully emitted provider",P.adopted_guard36.providers,D.providers);
 eq("old38 omission count",P.omission_contract.allowed_payloads,38);eq("new21 fully emitted objects",[P.omission_contract.additional_saved_object_count,P.omission_contract.additional_saved_object_bytes],[21,9255336]);
 const F=data("focused_results");eq("six recorded cases",F.cases,6);eq("six recorded passes",F.passed,6);eq("zero recorded failures",F.failed,0);eq("exact tested reader",F.reader,X.pins.added_reader);
 eq("current schema source",S.current_source,X.pins.source);eq("current schema plan",S.expected_plan,X.pins.plan);eq("current schema entry",S.entry_point,"observeOriginalGuard37(planRaw,input,readMember)");
 eq("current schema provider scope",S.current_scope.providers,59);eq("schema exact original36 anchor",S.historical_original36_manifest.pin,P.historical_original36_manifest);
 let parses=true;try{Function(src+";return observeOriginalGuard37;");}catch(e){parses=false;}ok("source parses without invocation",parses);
 return {schema:"P196_GUARD37_OBSERVER_STATIC_CHECKS_V1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{actual_observer_calls:0,synthetic_case_reruns:0,native_helper_or_source_invocations:0,endpoints:0,refs:0}};
}
