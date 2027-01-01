function reviewObserver31(T,H){
 const checks=[];const failures=[];
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(label,a,b)=>{const pass=canon(a)===canon(b);checks.push({label,pass});if(!pass)failures.push({label,actual:a,expected:b});};
 const ok=(label,v)=>eq(label,!!v,true);
 const J=k=>JSON.parse(T[k]),pin=k=>H.textPin(T[k]);
 const pinEq=(label,p,k)=>eq(label,p,pin(k));
 const dig=v=>{const p=H.textPin(canon(v));return{sha256:p.sha256,bytes:p.bytes};};
 const P=J("plan"),P0=J("parent_plan"),A=J("api"),S=T.source,S0=T.parent_source,SI=J("source_inverse"),PI=J("plan_inverse"),M=J("manifest"),Sel=J("selection"),SC=J("schema"),D=J("copy_descriptor"),CI=J("copy_interface"),CP=J("copy_peer"),C=J("control_peer"),PP=J("parent_peer"),AP=P.adopted_guard30;
 pinEq("Subject source pin",A.subject.source,"source");pinEq("Subject plan pin",A.subject.plan,"plan");pinEq("Subject input schema pin",A.subject.input_contract,"schema");
 pinEq("Parent source",A.parent.source,"parent_source");pinEq("Parent plan",A.parent.plan,"parent_plan");pinEq("Parent peer",A.parent.closed_peer,"parent_peer");
 eq("Parent closed source authority",PP.subject.source,A.parent.source);eq("Parent closed plan authority",PP.subject.plan,A.parent.plan);eq("Parent closed status",PP.status,"CLOSED_CURRENT_OBSERVER_SOURCE_PLAN_SCHEMA_UNCHANGED");
 pinEq("Whole source inverse pin",A.preservation.whole_source_inverse,"source_inverse");pinEq("Whole plan inverse pin",A.preservation.plan_inverse,"plan_inverse");
 eq("Source inverse29 regions",SI.regions.length,29);eq("Source inverse original bytes",SI.before_utf8,S0);eq("Source inverse successor bytes",SI.after_utf8,S);
 pinEq("Source inverse before pin",SI.before,"parent_source");pinEq("Source inverse after pin",SI.after,"source");
 let forward=S0;
 SI.regions.forEach((r,i)=>{eq("Forward source region "+i,forward.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);});
 eq("Forward source reconstructs entire successor",forward,S);
 let reverse=S;
 [...SI.regions].reverse().forEach((r,j)=>{eq("Reverse source region "+(SI.regions.length-1-j),reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);});
 eq("Reverse source reconstructs entire parent",reverse,S0);
 pinEq("Plan inverse before pin",PI.before,"parent_plan");pinEq("Plan inverse after pin",PI.after,"plan");
 eq("Plan change count",PI.changes.length,24);eq("Plan original key order",Object.keys(P0),PI.before_key_order);eq("Plan successor key order",Object.keys(P),PI.after_key_order);
 let planF=JSON.parse(T.parent_plan);
 for(const c of PI.changes){eq("Plan prior presence "+c.key,Object.hasOwn(planF,c.key),c.before_present);if(c.before_present)eq("Plan prior value "+c.key,planF[c.key],c.before);if(c.after_present)planF[c.key]=c.after;else delete planF[c.key];}
 planF=Object.fromEntries(PI.after_key_order.map(k=>[k,planF[k]]));eq("Plan exact forward serialization",JSON.stringify(planF,null,2)+"\n",T.plan);
 let planR=JSON.parse(T.plan);
 for(const c of [...PI.changes].reverse()){eq("Plan current presence "+c.key,Object.hasOwn(planR,c.key),c.after_present);if(c.after_present)eq("Plan current value "+c.key,planR[c.key],c.after);if(c.before_present)planR[c.key]=c.before;else delete planR[c.key];}
 planR=Object.fromEntries(PI.before_key_order.map(k=>[k,planR[k]]));eq("Plan exact reverse serialization",JSON.stringify(planR,null,2)+"\n",T.parent_plan);
 const changed=new Set(PI.changes.map(x=>x.key));
 for(const k of Object.keys(P0))if(!changed.has(k))eq("Unchanged plan field "+k,P[k],P0[k]);
 const begin=" const restored=[],ready=new Set();",end=" const savedRestored=[...restored];",insert=" let addedResult30=null;";
 ok("Unique prior provider begin",S.split(begin).length===2&&S0.split(begin).length===2);
 eq("Prior47 reader body literal",S.slice(S.indexOf(begin),S.indexOf(T.added30)),S0.slice(S0.indexOf(begin),S0.indexOf(end)));
 eq("Complete added30 block literal",SI.regions.at(-1).after,T.added30+"\n"+end);eq("Single exact added block occurrence",S.split(T.added30).length-1,1);
 pinEq("Added30 block pin",A.added_reader.complete_source_block,"added30");
 ok("No added remote/compiler entry",!/\bfetch\s*\(|\bXMLHttpRequest\b|\bchild_process\b|\bspawn\s*\(|\bexec\s*\(/.test(T.added30));
 for(const k of ["controller","authority","workflow"]){pinEq("Plan frozen "+k,P.frozen[k],"frozen_"+k);eq("Whole control peer "+k,C.subject[k],P.frozen[k]);eq("API frozen "+k,A.current_control.frozen[k],P.frozen[k]);}
 for(const [k,l]of [["manifest","manifest"],["selection","selection"],["interface","native_interface"]]){pinEq("Current "+k,P[k],l);eq("Whole control peer "+k,C.subject[k],P[k]);eq("API current "+k,A.current_control[k],P[k]);}
 pinEq("API whole current control peer",A.current_control.whole_peer,"control_peer");pinEq("Canonical current native API",A.current_control.canonical_author_API,"native_api");
 eq("Current whole peer status",C.status,"CLOSED_CURRENT_CORRECTED_FROZEN_CONTROL_DATA_AND_DELIVERY");
 eq("Whole current peer open findings",C.current_open_findings,[]);
 pinEq("Current945 context",P.current_consumption_context,"context945");eq("Current945 manifest context",M.current_consumption_context,P.current_consumption_context);eq("Current945 authority context",J("frozen_authority").current_consumption_context,P.current_consumption_context);
 eq("Current original30 snapshot",M.guard30_consumption_snapshot,P.guard30_consumption_snapshot);eq("Current authority original30 snapshot",J("frozen_authority").guard30_consumption_snapshot,P.guard30_consumption_snapshot);
 eq("Current counts equal native manifest",P.counts,M.counts);eq("Current14 targets",P.targets.length,14);
 eq("Current source bytes",P.targets.reduce((s,t)=>s+t.source.bytes,0),213148);eq("Current driver bytes",P.targets.reduce((s,t)=>s+t.driver.source.bytes,0),78858);eq("Current public types",P.targets.reduce((s,t)=>s+t.driver.public_type_count,0),89);eq("Current audits",P.targets.reduce((s,t)=>s+t.ordered_audits.length,0),66);
 P.targets.forEach((t,i)=>{const m=M.build_order[i];eq("Target index "+i,t.index,i);eq("Target module "+i,t.module,m.module);eq("Target source "+i,t.source,m.source);eq("Target imports "+i,t.imports,m.imports);eq("Target relative source "+i,t.relative_source,m.relative_source);eq("Target role "+i,t.role,m.role);eq("Target whole digest "+i,t.whole_target_digest,dig(m));eq("Target audit order "+i,t.ordered_audits,m.audits);ok("Target audits are strings "+i,t.ordered_audits.every(x=>typeof x==="string"));eq("Target literal source audit order "+i,t.literal_ordered_audits,m.literal_ordered_audits);eq("Target driver source "+i,t.driver.source,m.public_type_audit.source);eq("Target public type count "+i,t.driver.public_type_count,m.public_type_count);eq("Target driver audit order "+i,t.driver.audits,m.public_type_audit.audits);eq("Target source API "+i,t.source_api,m.author_api);eq("Target closed peer "+i,t.closed_source_peer,m.independent_peer);eq("Selected native target "+i,Sel.build_order[i],m);});
 eq("Base prior omission providers count",P.providers.length,38);
 for(const k of ["providers","adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","prior_guard29_qualification","guard29_consumption_snapshot","limits","runtime","official_sdk_modules"])eq("Retained foundation field "+k,P[k],P0[k]);
 eq("Added provider count",AP.providers.length,2);pinEq("Added descriptor",AP.descriptor,"copy_descriptor");pinEq("Added helper",AP.helper,"copy_helper");
 eq("Component peer helper",CP.subject.helper,AP.helper);eq("Component peer descriptor",CP.subject.descriptor,AP.descriptor);
 eq("Added complete providers",AP.providers,D.providers);eq("Added exact expected records",AP.expected_records,CI.result.expected.copies);eq("Added exact result",AP.expected_result,CI.result.expected);
 eq("Added result path",AP.result_path,CI.result.path);eq("Added retained carriers",AP.retained,CI.output_carriers.fully_emitted_objects);eq("Added restore paths",AP.restore_receipt_paths,CI.output_carriers.restore_receipts);
 eq("Original target records",AP.original_targets,D.original_targets);eq("Original complete partition",AP.original_partition,D.original_partition);eq("Original manifest",AP.original_manifest,D.original_manifest);
 eq("Original adoption authority",AP.authorities.adoption.pin,D.authorities.adoption);pinEq("Original adoption saved bytes",AP.authorities.adoption.pin,"adoption30");
 eq("Original two admitted authorities",AP.original_partition.admissions.map(x=>({module:x.module,source:x.source,object:x.object})),AP.providers.map(x=>({module:x.module,source:x.source,object:x.object})));
 eq("Original rejection count",AP.original_partition.rejected.length,2);eq("Original uninvoked count",AP.original_partition.uninvoked_sources.length,10);eq("Original consumed count",AP.original_partition.consumed.length,4);
 eq("New copied object bytes",AP.providers.reduce((s,x)=>s+x.object.bytes,0),536560);eq("Retained original type count",AP.providers.reduce((s,x)=>s+x.public_type_count,0),15);eq("Retained original audit count",AP.providers.reduce((s,x)=>s+x.ordered_audits.length,0),9);eq("No new type credit",AP.new_type_or_audit_credit,0);
 for(const [name,r]of Object.entries(AP.authorities)){eq("Original authority "+name,r.pin,D.authorities[name]);eq("Original authority output path "+name,r.path,"adopted_guard30_evidence/"+name.toUpperCase()+".json");ok("Helper writes original authority "+name,T.copy_helper.includes('name.upper() + ".json"')||T.copy_helper.includes('name.upper()+".json"')||T.copy_helper.includes("name.upper()")); }
 AP.providers.forEach((p,j)=>{const r=AP.expected_records[j];eq("Added composite index "+j,p.index,47+j);eq("Added record module "+j,r.module,p.module);eq("Added record source "+j,r.source,p.source);eq("Added record object "+j,r.object,p.object);eq("Added record imports "+j,r.imports,p.imports);eq("Added record original driver "+j,r.original_driver,p.driver);eq("Added record retained "+j,r.retained_and_fully_emitted,{path:p.retained_path,pin:p.object});eq("Source output path "+j,AP.source_paths[j],"adopted_guard30_evidence/source_"+p.original_index+"/SOURCE.lean.txt");eq("Driver output path "+j,AP.driver_paths[j],"adopted_guard30_evidence/source_"+p.original_index+"/AUDIT.lean.txt");eq("Each copy ten evidence files "+j,Object.keys(AP.evidence[j]).length,10);for(const[k,v]of Object.entries(AP.evidence[j])){eq("Evidence pin "+j+"/"+k,v.pin,p.evidence[k]);eq("Evidence output path "+j+"/"+k,v.path,"adopted_guard30_evidence/source_"+p.original_index+"/"+k+".original");}for(const k of ["new_full_public_type_credit","source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","new_external_archive_acquisitions","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"])eq("Copy zero "+j+"/"+k,r[k],0);});
 const ivStart=T.validate.indexOf('save(OUT/"INPUTS_VERIFIED.json",')+'save(OUT/"INPUTS_VERIFIED.json",'.length;
 let emitted=T.validate.slice(ivStart,T.validate.indexOf(")\n    return m",ivStart)).replace(/m\["([^"]+)"\]/g,(_,k)=>JSON.stringify(M[k]));
 const emittedRecord=JSON.parse(emitted);
 const exStart=S.indexOf('eq("Actual current input verification",iv,')+'eq("Actual current input verification",iv,'.length;
 let expected=S.slice(exStart,S.indexOf(");",exStart)).replace(/([{,]\s*)([A-Za-z_][A-Za-z0-9_]*)(\s*:)/g,'$1"$2"$3');
 expected=expected.replace(/\b(m|P)\.([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)/g,(_,root,path)=>JSON.stringify(path.split(".").reduce((v,k)=>v[k],root==="m"?M:P)));
 const expectedRecord=JSON.parse(expected);
 eq("Exact41-field emitted current input",expectedRecord,emittedRecord);eq("Current input field count",Object.keys(expectedRecord).length,41);eq("Current exclusions945",expectedRecord.excluded_previously_entered_or_qualified_source_ids,945);
 for(const name of ["guard30_consumption_snapshot","adopted_guard30_descriptor","adopted_guard30_restore_result"]){ok("Main emits current "+name,T.main.includes('"'+name+'"'));ok("Observer binds current "+name,S.includes("record."+name));}
 ok("Finalizer includes added30 saved object field",T.finalizer.includes("adopted_guard30_saved_objects"));eq("Manifest finalizer exact two retained paths",M.adopted_guard30_retention,AP.retained);ok("Finalizer reads manifest retention",T.finalizer.includes('specs=CURRENT_MANIFEST["adopted_guard30_retention"]'));
 for(const [label,term]of [
 ["Added objects/source/driver bytes verified","const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);"],
 ["Every prior source/type stream read","for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);"],
 ["Added ready only after clean shared and per-object evidence","if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);"],
 ["Added source and full type PASS exact","qualified0?.status===\"PASS\"&&qualified0?.usable_fresh_object===true"],
 ["Both original30 objects excluded from omission","!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path)"],
 ["Final added object emission equality","cloudInventory.adopted_guard30_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true}"],
 ["Ordered original30 source/type stdout plus stderr","audits(both,p.ordered_audits,\"Preserved original30 \"+label+\" \"+p.module)"],
 ["Current whole original30 readiness49","restored.length===49&&ready.size===49"],
 ["Finalizer actual files checked","if kept: check(path.read_bytes(),spec[\"pin\"],\"Final retained original30 admitted object\")"],
 ["Finalizer omission exclusion","spec[\"path\"] not in OMITTED_PRIOR_CLOUD_FILES"]
 ])ok(label,(label.startsWith("Finalizer")?T.finalizer:T.added30).includes(term));
 ok("Current batch/cache loop covers both",S.includes('for(const [label,record] of [["Batch",batch],["Cache",cache]])'));
 pinEq("Schema exact plan",SC.expected_plan,"plan");eq("Schema exact current input",SC.input.schema,"P196_GUARD31_ORIGINAL_RESULT_INPUT_V1");eq("Schema current counts",SC.inherited_saved_scope.total_providers,49);eq("Schema old38 scope",SC.unchanged_scope.old38_omission_payloads,38);eq("Schema added30 count",SC.added_scope.fully_emitted_added_objects,2);eq("Schema added30 bytes",SC.added_scope.fully_emitted_added_object_bytes,536560);eq("Schema added30 source/evidence",SC.added_scope.twenty_original30_source_type_evidence_files_emitted,true);
 const R=J("results");
 pinEq("Synthetic recorded subject source",R.source,"source");pinEq("Synthetic recorded subject plan",R.plan,"plan");pinEq("Synthetic added fixture",R.fixture,"fixture");pinEq("Synthetic adapter",R.adapter,"adapter");pinEq("Synthetic inherited fixture",R.inherited_fixture,"inherited_fixture");
 eq("Exactly eight recorded focused cases",R.cases.length,8);eq("Eight recorded passes",R.passed,8);eq("No recorded synthetic failures",R.failed,0);
 R.cases.forEach((r,i)=>{eq("Recorded case PASS "+r.name,r.pass,true);eq("Case uses no actual31 "+r.name,r.actual31_evidence_used,false);eq("Case executes no provider/native/endpoints "+r.name,r.source_provider_type_or_endpoint_execution,0);if(i===0){eq("Full synthetic case14 admissions",r.adoptable_count,14);eq("Full synthetic case both objects",r.added0_object_read&&r.added1_object_read,true);}else eq("Negative synthetic case noadmission "+r.name,r.adoptable_count,0);});
 eq("API subject agrees index",J("index").subject,A.subject);
 const rawByGit=new Map(Object.keys(T).map(k=>[pin(k).git_blob,T[k]]));
 const files=[...J("map").files,...J("append").files];
 eq("Exactly19 author placements",files.length,19);eq("Unique19 author paths",new Set(files.map(x=>x.path)).size,19);
 files.forEach((r,i)=>{ok("Delivery cached body "+i,rawByGit.has(r.git_blob));if(rawByGit.has(r.git_blob)){const p=H.textPin(rawByGit.get(r.git_blob));eq("Delivery whole identity "+i,{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256},p);}});
 for(const r of J("index").files)ok("Index file present in map "+r.path,files.some(x=>canon(x)===canon(r)));
 pinEq("Append exact base map",J("append").base_map,"map");
 eq("API current whole control peer binding",A.current_control.whole_peer,pin("control_peer"));eq("API eight synthetic cases",A.focused_synthetic.cases,8);eq("API author execution actual0",A.execution.actual_result_observer_calls,0);
 const hand=J("handoff");
 for(const[k,l]of [["INDEX","index"],["API","api"],["MAP","map"],["source","source"],["plan","plan"],["schema","schema"],["source_inverse","source_inverse"],["plan_inverse","plan_inverse"]])pinEq("Final handoff "+k,hand[k],l);
 eq("Final handoff frozen controls",hand.current_frozen,P.frozen);
 return{schema:"P196_GUARD31_OBSERVER_INDEPENDENT_STATIC_CHECKS_V1",status:failures.length?"OPEN_REVIEWER_OR_SUBJECT_FINDINGS":"PASS",comparisons:checks.length,findings:failures.length,checks,failed:failures,execution:{observer_calls:0,synthetic_observer_calls:0,source_provider_type_native_calls:0,original_endpoint_or_archive_requests:0,ref_actions:0}};
}
