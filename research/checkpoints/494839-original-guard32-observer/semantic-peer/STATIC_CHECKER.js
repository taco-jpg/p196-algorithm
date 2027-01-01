function checkObserver32Delta(T,H){
 const checks=[],failures=[];
 const ok=(name,v)=>{const r={name,pass:!!v};checks.push(r);if(!r.pass)failures.push(r);return !!v;};
 const eq=(name,a,b)=>ok(name,H.equal(a,b));
 const raw=n=>{if(typeof T[n]!=="string")throw Error("Missing static text: "+n);return T[n];};
 const obj=n=>JSON.parse(raw(n)), pin=n=>H.textPin(raw(n));
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const clone=x=>JSON.parse(JSON.stringify(x));
 const P=obj("plan"),Q=obj("parent_plan"),S=raw("source"),B=raw("parent_source"),I=obj("source_inverse"),J=obj("plan_inverse"),D=obj("copy_descriptor"),A=P.adopted_guard31,M=obj("manifest"),Sel=obj("selection"),C=obj("context"),R=obj("schema"),CP=obj("control_peer"),PP=obj("parent_peer");
 const snip=(text,start,end)=>{const a=text.indexOf(start),b=text.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing literal boundary "+start);return text.slice(a,b);};
 eq("Source inverse original identity",I.before,pin("parent_source"));eq("Source inverse current identity",I.after,pin("source"));
 eq("Source inverse entire before text",I.before_utf8,B);eq("Source inverse entire after text",I.after_utf8,S);eq("Source inverse30 regions",I.regions.length,30);
 let x=B;
 for(const [i,r]of I.regions.entries()){ok("Forward source "+i+" "+r.label,x.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}
 eq("Forward source whole bytes",x,S);
 for(const [i,r]of [...I.regions].reverse().entries()){ok("Reverse source "+i+" "+r.label,x.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);x=x.slice(0,r.start_utf16)+r.before+x.slice(r.start_utf16+r.after.length);}
 eq("Reverse source whole bytes",x,B);
 eq("Parent closed peer source",PP.subject.source,pin("parent_source"));eq("Parent closed peer plan",PP.subject.plan,pin("parent_plan"));
 eq("Source immutable plan constant",JSON.parse(S.match(/const pp=(\{[^\n]+\});/)[1]),pin("plan"));
 eq("Current parent plan",P.parent_plan,pin("parent_plan"));eq("Current parent observer",P.parent_observer,pin("parent_source"));
 eq("Hash and encoding helpers literal",S.slice(0,S.indexOf("async function observeOriginalGuard32")),B.slice(0,B.indexOf("async function observeOriginalGuard31")));
 const oldReaders=snip(B," const restored=[],ready=new Set();"," const savedRestored=[...restored];"),newReaders=snip(S," const restored=[],ready=new Set();"," const savedRestored=[...restored];"),addition=I.regions.at(-1).after.replace(I.regions.at(-1).before,"");
 eq("All old49 reader bytes literal",newReaders.replace(addition,""),oldReaders);
 ok("New reader embedded literal",S.includes(raw("reader").trim()));eq("One added31 block",(S.match(/let addedResult31=null;/g)||[]).length,1);
 const oldGate=snip(B," const savedRestored=[...restored];","\n if(!complete){"),newGate=snip(S," const savedRestored=[...restored];","\n if(!complete){");
 eq("Source/type/disposition gate literal except current path/origin",newGate,oldGate.replaceAll("/p196-original-guard31-","/p196-original-guard32-").replaceAll("ORIGINAL_GUARD31_SOURCE_BUILD","ORIGINAL_GUARD32_SOURCE_BUILD"));
 const DI=obj("reader_derivation");ok("Derivation old reader literal in parent",B.includes(DI.before_utf8.trim()));eq("Derivation original pin",H.textPin(DI.before_utf8),DI.before);eq("Derivation current pin",pin("reader"),DI.after);
 x=DI.before_utf8;for(const r of DI.regions){if(x.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw Error("Reader forward mismatch "+r.label);x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}
 eq("New reader full forward",x,raw("reader"));eq("New reader full after",x,DI.after_utf8);
 for(const r of [...DI.regions].reverse()){if(x.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("Reader reverse mismatch "+r.label);x=x.slice(0,r.start_utf16)+r.before+x.slice(r.start_utf16+r.after.length);}
 eq("New reader full reverse",x,DI.before_utf8);
 eq("Plan inverse original",J.before,pin("parent_plan"));eq("Plan inverse current",J.after,pin("plan"));eq("Plan inverse24 fields",J.operations.length,24);
 let z=clone(Q);for(const r of J.operations){eq("Plan before presence "+r.key,Object.hasOwn(z,r.key),r.before_present);if(r.before_present)eq("Plan before value "+r.key,z[r.key],r.before);if(r.after_present)z[r.key]=clone(r.after);else delete z[r.key];}
 eq("Plan forward entire serialized bytes",JSON.stringify(z,null,2)+"\n",raw("plan"));
 for(const r of [...J.operations].reverse()){eq("Plan reverse value "+r.key,z[r.key],r.after);if(r.before_present)z[r.key]=clone(r.before);else delete z[r.key];}
 eq("Plan reverse entire serialized bytes",JSON.stringify(z,null,2)+"\n",raw("parent_plan"));
 const changed=new Set(J.operations.map(r=>r.key));for(const k of Object.keys(Q))if(!changed.has(k))eq("Unchanged plan field "+k,P[k],Q[k]);

 eq("Expected-only plan status",P.status,"EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE");
 for(const k of ["controller","authority","workflow"]){eq("Frozen "+k,P.frozen[k],pin(k));eq("Current whole peer "+k,CP.subject[k],P.frozen[k]);}
 for(const k of ["manifest","selection","interface"]){eq("Current "+k,P[k],pin(k));eq("Whole control peer "+k,CP.subject[k],P[k]);}
 eq("Root exact freeze",P.current_control_review.freeze.git_blob,"22f98f2281423e9139f2ffc0ce1bee14d5202fac");
 eq("Historical pending peer marker retained",P.current_control_review.status,"CURRENT_ROOT_FROZEN_CONTROL_DISTINCT_PEER_PENDING");
 ok("Additive whole peer closed",CP.status.startsWith("CLOSED_")&&CP.open_findings.length===0);
 for(const k of ["task","checkpoint_root","workflow_path","activation_path","limits","runtime"])eq("Plan native "+k,P[k],M[k]);
 eq("Native counts",P.counts,M.counts);eq("Selection order",Sel.build_order,M.build_order);
 eq("Context pin",P.current_consumption_context,pin("context"));eq("947 exclusions",C.count,947);eq("Context actual31",C.guard31_adoption,P.guard31_consumption_snapshot.adoption);eq("Two consumed entries",C.entered_guard31_count,2);
 for(const k of ["guard31_consumption_snapshot","current_consumption_context"]){eq("Manifest "+k,M[k],P[k]);eq("Authority "+k,obj("authority")[k],P[k]);}
 const providers=[...P.providers,...[25,26,27,28].map(g=>P["adopted_guard"+g].provider),...P.saved_affine.providers,...P.adopted_guard30.providers,...A.providers];
 eq("Composite50",providers.length,50);eq("Base38",P.providers.length,38);eq("Exact indices",providers.map(p=>p.index),Array.from({length:50},(_,i)=>i));
 eq("Original object bytes",providers.reduce((n,p)=>n+p.object.bytes,0),35332896);eq("External25",providers.filter(p=>p.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);eq("Native/affine25",providers.filter(p=>p.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 eq("Unique50 modules",new Set(providers.map(p=>p.module)).size,50);
 const ready=new Set();for(const p of providers){ok("Provider precedence "+p.module,(p.imports||[]).every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));ready.add(p.module);}
 eq("17 targets",P.targets.length,17);eq("89 types",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),89);eq("67 audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),67);
 eq("224038 source bytes",P.targets.reduce((n,t)=>n+t.source.bytes,0),224038);eq("89173 driver bytes",P.targets.reduce((n,t)=>n+t.driver.source.bytes,0),89173);
 for(const [i,t]of P.targets.entries()){
  const m=M.build_order[i],p=H.textPin(canon(m));
  for(const k of ["index","module","source","relative_source","role","imports","evidence_kind"])eq("Target"+i+" "+k,t[k],m[k]);
  eq("Target"+i+" ordered audits",t.ordered_audits,m.audits);eq("Target"+i+" literal audits",t.literal_ordered_audits,m.literal_ordered_audits);
  eq("Target"+i+" whole driver",t.driver,m.public_type_audit);eq("Target"+i+" whole digest",t.whole_target_digest,{sha256:p.sha256,bytes:p.bytes});
  eq("Target"+i+" source API",t.source_api,m.author_api);eq("Target"+i+" source peer",t.closed_source_peer,m.independent_peer);
  eq("Target"+i+" source path",t.source_path,"source_"+i+"/SOURCE.lean.txt");eq("Target"+i+" object path",t.source_object_path,"source_"+i+"/"+t.module.split(".").at(-1)+".olean");eq("Target"+i+" type path",t.type_folder,"source_"+i+"_public_types");
  ok("Target"+i+" fresh identity",!C.excluded_source_ids.includes(t.source.git_blob));ok("Target"+i+" dependency precedence",t.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));ready.add(t.module);
 }
 for(let i=1;i<=12;i++)for(const k of ["module","source","imports","ordered_audits","driver","source_api","closed_source_peer"])eq("Old uninvoked"+i+" "+k,P.targets[i][k],Q.targets[i+1][k]);
 eq("Growth not selected",P.targets.some(t=>t.source.git_blob===A.providers[0].source.git_blob),false);eq("Fresh Lineage",P.targets[0].source.git_blob,"b3544bca6184978da2c6a02272ce8b56fe9feb73");ok("Rejected6eed consumed",C.excluded_source_ids.includes("6eed976d2b7b75ddeecbe205804421a3130d3970"));
 eq("Added descriptor",A.descriptor,pin("copy_descriptor"));eq("Added helper",A.helper,pin("copy_helper"));eq("Added provider row",A.providers,D.providers);
 for(const k of ["original_targets","original_partition","original_manifest"])eq("Original31 "+k,A[k],D[k]);
 for(const [name,r]of Object.entries(A.authorities)){eq("Authority "+name,r.pin,D.authorities[name]);eq("Authority path "+name,r.path,"adopted_guard31_evidence/"+name.toUpperCase()+".json");}
 eq("Snapshot whole original authority set",P.guard31_consumption_snapshot,D.authorities);eq("Original observation",A.observation,D.authorities.observation);eq("Original observer peer",A.observer_peer,D.authorities.observer_peer);
 const p=D.providers[0],ad=obj("adoption"),q=ad.source_and_type_admissions[0];
 eq("Whole original qualification digest",H.textPin(canon(q)+"\n"),p.qualification.whole_row_digest);
 for(const k of ["module","source","object","driver"])eq("Admitted "+k,q[k],p[k]);
 eq("Adoption pin",D.authorities.adoption,pin("adoption"));eq("Adoption status",ad.status,"VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION");eq("Adoption1658",ad.comparisons,1658);
 eq("One admission",ad.source_and_type_admissions.length,1);eq("Two consumed",ad.consumed.length,2);eq("Twelve uninvoked",ad.uninvoked.length,12);eq("One rejection",ad.rejected_sources.length,1);
 eq("Original source audits",q.ordered_source_audits,p.ordered_audits);eq("Original type audits",q.ordered_type_audits,p.ordered_audits);
 eq("No new qualification",p.qualification.new_public_type_credit,0);eq("Original13 types",A.original_public_types,13);eq("Original11 audits",A.original_ordered_audits,11);eq("No new type/audit credit",A.new_type_or_audit_credit,0);

 eq("Retention exact native metadata",A.retained,M.adopted_guard31_retention);eq("One retained raw object",A.retained,[{path:p.retained_path,pin:p.object}]);
 eq("Result path",A.result_path,"RESTORED_ADOPTED_GUARD31.json");eq("Restore receipt path",A.restore_receipt_paths,["restored_49/RESTORE_RECEIPT.json"]);
 eq("Copied source path",A.source_paths,["adopted_guard31_evidence/source_0/SOURCE.lean.txt"]);eq("Copied driver path",A.driver_paths,["adopted_guard31_evidence/source_0/AUDIT.lean.txt"]);
 for(const [name,r]of Object.entries(A.evidence[0])){eq("Evidence pin "+name,r.pin,p.evidence[name]);eq("Evidence path "+name,r.path,"adopted_guard31_evidence/source_0/"+name+".original");}
 eq("Ten original evidence streams",Object.keys(A.evidence[0]).length,10);
 const rec={index:49,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:M.adopted_guard31_retention[0],new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
 eq("Copied record exact helper emission",A.expected_records,[rec]);
 eq("Result exact helper emission",A.expected_result,{schema:"P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:M.adopted_guard31_descriptor,original_adoption:D.authorities.adoption,copies:[rec],retained_and_fully_emitted:M.adopted_guard31_retention,counts:D.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0});
 const inv=obj("inventory");eq("Inventory pin",D.authorities.inventory,pin("inventory"));eq("Inventory counts",inv.counts,{files:245,chunks:532,raw_bytes:12683917,binary_files:13});eq("Inventory array222",Array.isArray(inv.published_unique_blobs)&&inv.published_unique_blobs.length,222);
 const members=new Map(inv.files.map(r=>[r.path,r.pin]));eq("245 unique original paths",members.size,245);for(const r of p.original_members)eq("Original member "+r.path,members.get(r.path),r.pin);
 const parsePy=block=>{const out={};for(const a of block.matchAll(/"([^"]+)"\s*:\s*(m\["([^"]+)"\]|"([^"]*)"|([0-9]+))/g))out[a[1]]=a[3]?M[a[3]]:a[4]!==undefined?a[4]:Number(a[5]);return out;};
 const parseJs=block=>{const out={};for(const a of block.matchAll(/([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(P\.current_inputs_verified\.status|P\.[A-Za-z_][A-Za-z0-9_]*|m\.[A-Za-z_][A-Za-z0-9_]*|[0-9]+)/g)){const v=a[2];out[a[1]]=v==="P.current_inputs_verified.status"?P.current_inputs_verified.status:v.startsWith("P.")?P[v.slice(2)]:v.startsWith("m.")?M[v.slice(2)]:Number(v);}return out;};
 const nativeInputs=parsePy(snip(raw("validate"),'save(OUT/"INPUTS_VERIFIED.json",{',"\n    return m"));
 const readerInputs=parseJs(snip(S,'eq("Actual current input verification",iv,{','\n if(findings.length!==inputBefore)'));
 eq("Native43 input fields",Object.keys(nativeInputs).length,43);eq("Observer43 input fields",Object.keys(readerInputs).length,43);eq("Whole input expectation equals native emission",readerInputs,nativeInputs);
 const reader=raw("reader");
 for(const [name,needle]of [
 ["full source driver object",'const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);'],
 ["ten original streams",'for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);'],
 ["whole qualification",'textPin(canonical(admitted)+"\\n"),p.qualification.whole_row_digest'],
 ["exact old49 rows",'eq("Original31 whole prior49 rows",b?.restored_original_cache,restored);'],
 ["correct array inventory",'Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===222'],
 ["two consumed",'adoption?.consumed?.length===2'],
 ["twelve uninvoked",'adoption?.uninvoked?.length===12'],
 ["complete source/type PASS",'qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true'],
 ["no omission widening",'!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path)'],
 ["ready only after all checks",'if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);'],
 ["final retention",'cloudInventory.adopted_guard31_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true}'],
 ["exact50",'restored.length===50&&ready.size===50']
 ])ok("Added reader "+name,reader.includes(needle));
 for(const name of ["adopted_guard31_saved_objects","P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1","RESTORED_ADOPTED_GUARD31.json"])ok("Finalizer exact "+name,raw("finalizer").includes(name));
 for(const name of ["guard31_consumption_snapshot","adopted_guard31_descriptor","adopted_guard31_restore_result"])eq("BATCH/cache emit "+name,(raw("main").match(new RegExp('"'+name+'"',"g"))||[]).length,name==="adopted_guard31_restore_result"?2:4);
 ok("Restore before source loop",raw("main").indexOf("adopted31=restore_adopted_guard31")<raw("main").indexOf('for index,target in enumerate(m["build_order"])'));
 eq("Original38 omissions",P.omission_contract.allowed_payloads,38);eq("Original omission payload bytes",P.omission_contract.payload_bytes,Q.omission_contract.payload_bytes);
 eq("12 full additional objects",P.omission_contract.additional_saved_object_count,12);eq("Full additional object bytes",P.omission_contract.additional_saved_object_bytes,5655456);eq("No additional omission",P.omission_contract.additional_saved_object_omission_allowed,false);
 eq("Schema exact plan",R.expected_plan,pin("plan"));eq("Schema input",R.input.schema,"P196_GUARD32_ORIGINAL_RESULT_INPUT_V1");
 eq("Schema50 providers",R.inherited_saved_scope.total_providers,50);eq("Schema17 targets",R.inherited_saved_scope.new_source_targets,17);eq("Schema89 types",R.inherited_saved_scope.full_public_types,89);eq("Schema67 audits",R.inherited_saved_scope.ordered_audits,67);
 eq("Schema one added object",R.added_scope.fully_emitted_added_objects,1);eq("Schema zero new credit",R.added_scope.new_type_or_audit_credit,0);eq("Schema exact947",R.added_scope.current_consumption_context,pin("context"));
 return{schema:"P196_GUARD32_INDEPENDENT_OBSERVER_CORE_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS",subject:{source:pin("source"),plan:pin("plan"),schema:pin("schema")},comparisons:checks.length,checks,findings:failures,execution:{observer:0,controller:0,source_provider_type:0,original_endpoints:0,archives:0,refs:0},qualification:"Static text/data/hash/inverse checks only. No observer or native evidence execution; original qualification is reused through exact saved authority bindings."};
}
