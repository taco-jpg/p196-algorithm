function checkCore97Source(packet,H){
 const checks=[];const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canon(a)===canon(b), check=(name,pass)=>checks.push({name,pass:Boolean(pass)});
 const {baseline,current,inverse,api,contract,restoration,additional_api,docs}=packet;
 for(const [name,x]of Object.entries({baseline,current,inverse,api,contract,restoration,additional_api}))check(name+" full bytes",eq(H.pin(x.raw),x.pin));
 const replaceOnce=(s,a,b,label)=>{const i=s.indexOf(a);if(i<0||s.indexOf(a,i+a.length)>=0)throw Error(label+" unique complete region");return s.slice(0,i)+b+s.slice(i+a.length)};
 let forward=baseline.raw;for(const [i,op] of inverse.value.operations.entries()){forward=replaceOnce(forward,op.before,op.after,"forward "+i);check("forward whole region "+i,true)}
 check("whole forward exact",forward===current.raw);
 let reverse=current.raw;for(const [i,op]of [...inverse.value.operations].reverse().entries()){reverse=replaceOnce(reverse,op.after,op.before,"reverse "+i);check("inverse whole region "+i,true)}
 check("whole inverse exact",reverse===baseline.raw);
 const a=api.value,c=contract.value,r=restoration.value;
 check("API complete count",a.definitions.length===38&&new Set(a.definitions.map(x=>x.name)).size===38);
 check("API unchanged count",a.definitions.filter(x=>x.byte_identical_to_baseline).length===32);
 check("API changed names",eq(a.definitions.filter(x=>x.baseline_pin&&!x.byte_identical_to_baseline).map(x=>x.name),["validate_scope","restore_foundation","emit_retained_text","main"]));
 check("API added names",eq(a.definitions.filter(x=>!x.baseline_pin).map(x=>x.name),["authenticate_core97_additions","authenticate_core97_originals"]));
 for(const d of a.definitions){
  check(d.name+" complete current body",current.raw.includes(d.complete_source)&&eq(H.pin(d.complete_source),d.source_pin));
  check(d.name+" exact complete signature",d.signature===d.complete_source.slice(0,d.complete_source.indexOf("\n")));
  if(d.baseline_pin)check(d.name+" complete baseline body",baseline.raw.includes(d.baseline_complete_source)&&eq(H.pin(d.baseline_complete_source),d.baseline_pin));
  if(d.byte_identical_to_baseline)check(d.name+" whole old body unchanged",d.complete_source===d.baseline_complete_source);
  check(d.name+" all called controller bodies present",d.called_controller_names.every(n=>a.definitions.some(y=>y.name===n)));
 }
 check("header complete exact",current.raw.startsWith(a.header.complete_source)&&baseline.raw.startsWith(a.header.baseline_complete_source));
 check("tail complete exact",current.raw.endsWith(a.tail.complete_source)&&a.tail.complete_source===a.tail.baseline_complete_source);
 for(const field of ["scope","subjects","imports","external","foundation_bundle","original_objects","limits","additional_originals_api","additional_metadata_bindings","selected_additional_modules","additional_originals","prior_additional_verifications","current_recent_selection","dependency_order","original_order","branch","workflow","owned_prefix"]){check("contract/restoration "+field,eq(c[field],r[field]))}
 const originalRows=r.foundation_bundle.selected.concat(r.original_objects),subjectNames=r.subjects.map(x=>x.module),allNames=originalRows.map(x=>x.module).concat(subjectNames);
 check("exact 37+8+2 scope",r.foundation_bundle.selected.length===37&&r.original_objects.length===8&&r.subjects.length===2&&new Set(allNames).size===47);
 check("all 47 import nodes",eq(Object.keys(r.imports).sort(),[...allNames].sort()));
 check("topological order unique",r.dependency_order.length===47&&new Set(r.dependency_order).size===47&&eq([...r.dependency_order].sort(),[...allNames].sort()));
 const position=Object.fromEntries(r.dependency_order.map((n,i)=>[n,i]));
 for(const n of r.dependency_order)check(n+" exact topological imports",r.imports[n].every(d=>r.external.includes(d)||(Object.hasOwn(position,d)&&position[d]<position[n])));
 check("original order exact",eq(r.original_order,r.dependency_order.filter(n=>!subjectNames.includes(n))));
 check("subjects uninvoked exact four audits",r.subjects.every(s=>s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED")&&r.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===4);
 check("two dependent subject graph",eq(r.imports[subjectNames[1]],[subjectNames[0]]));
 const sel=r.current_recent_selection;
 check("two historical rows excluded from install",sel.metadata_only_rows.length===2&&sel.metadata_only_modules.length===2&&sel.metadata_only_rows_never_restored===true&&sel.metadata_only_modules.every(m=>!allNames.includes(m)));
 check("historical selection exact five",sel.historical_api_modules.length===5&&eq(sel.historical_api_modules,r.selected_recent_modules));
 check("current selection exact five",sel.current_modules.length===5&&new Set(sel.current_modules).size===5&&sel.current_modules.every(m=>r.original_objects.some(x=>x.module===m)));
 check("new two selected exact",eq(additional_api.value.original_objects,r.additional_originals)&&eq(additional_api.value.selected_modules,r.selected_additional_modules));
 check("additional 12 metadata files",Object.keys(r.additional_metadata_bindings).length===12);
 for(const [name,pin]of Object.entries(r.additional_metadata_bindings)){const doc=docs[name];check(name+" exact staged full bytes",!!doc&&eq(doc.pin,pin)&&eq(H.pin(doc.raw),pin));}
 const blocks=Object.fromEntries(a.definitions.map(x=>[x.name,x.complete_source]));
 const wrapper=blocks.authenticate_core97_originals,main=blocks.main;
 check("wrapper inherited history call",wrapper.includes('authenticate_recent_originals(historical_manifest, gate, output)')&&wrapper.includes('list(manifest["original_objects"]) + historical_rows'));
 check("wrapper filters historical Local2 before restore",wrapper.includes('if r["module"] not in historical_modules')&&wrapper.includes('current = inherited_selected + additions["objects"]'));
 check("wrapper returns mandatory raw gate",wrapper.includes('"REQUIRED_BEFORE_INSTALL"')&&wrapper.includes('"historical_only_payloads_restored": False'));
 check("main uses current wrapper",main.includes('result["recent_originals"] = authenticate_core97_originals(manifest, gate, output)'));
 check("all five raw identities checked",main.includes('len(recent_records) == 5')&&main.includes('== "EXACT_BEFORE_INSTALL"'));
 check("raw verify/copy before exact flag",main.indexOf('original = decode_object(')<main.indexOf('copy_original(original,')&&main.indexOf('copy_original(original,')<main.indexOf('recent_records[module]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"'));
 check("restore foundation 37 exact",blocks.restore_foundation.includes('inventory["selected_object_files"] == 37')&&blocks.restore_foundation.includes('"EXACT_37_ORIGINALS_RESTORED"')&&blocks.restore_foundation.includes('selected_objects=37'));
 check("unchanged limits",r.limits.per_subject_wall_seconds===1200&&r.limits.per_subject_address_space_bytes===6442450944&&r.limits.per_subject_log_bytes===33554432&&r.limits.per_subject_file_bytes===67108864);
 check("three unchanged authenticity helpers",["authenticate_late_original","authenticate_recent_originals","authenticate_qualified_forward"].every(n=>a.definitions.find(x=>x.name===n).byte_identical_to_baseline));
 check("exact result marker",main.includes('print("'+c.result_marker+'" + encoded, flush=True)'));
 check("exact retained prefix",blocks.emit_retained_text.includes(c.retained_marker_prefix)&&blocks.emit_retained_text.includes(c.retained_schema));
 check("fixed 38 declared",c.required_synthetic_cases===38&&r.required_synthetic_cases===38&&blocks.validate_scope.includes('manifest["required_synthetic_cases"] == 38'));
 const passed=checks.filter(x=>x.pass).length;
 return {schema:"p196-remaining97-core-two-author-static-comparison-v1",status:passed===checks.length?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks,passed,total:checks.length,failed:checks.filter(x=>!x.pass),source:current.pin,baseline:baseline.pin,inverse:inverse.pin,api:api.pin,contract:contract.pin,restoration:restoration.pin,python_AST_invocations:0,fixture_invocations:0,controller_invocations:0,native_invocations:0,raw_gzip_decodes:0,canonical_acceptance:false,ledger_adoption:false};
}
