function reviewGuard38Observer(I,H){
 const checks=[];const ok=(label,value)=>checks.push({label,ok:!!value});const eq=(label,a,b)=>ok(label,H.equal(a,b));
 const P=I.plan,M=I.manifest,A=P.adopted_guard37,V=I.inverse;
 eq("Whole parent observer identity",H.textPin(V.whole_parent_utf8),I.pins.parent_source);
 eq("Whole current observer identity",H.textPin(V.whole_current_utf8),I.pins.source);
 eq("Author inverse parent",V.parent,I.pins.parent_source);eq("Author inverse current",V.current,I.pins.source);
 eq("Retained parent source bytes",V.whole_parent_utf8,I.parent_source);eq("Retained current source bytes",V.whole_current_utf8,I.source);
 eq("Exact changed source regions",V.regions.length,24);
 let text=I.parent_source;
 for(const r of V.regions){eq("Forward source region "+r.label,text.slice(r.offset,r.offset+r.before.length),r.before);text=text.slice(0,r.offset)+r.after+text.slice(r.offset+r.before.length);}
 eq("Complete forward source reconstruction",text,I.source);
 for(const r of [...V.regions].reverse()){eq("Reverse source region "+r.label,text.slice(r.offset,r.offset+r.after.length),r.after);text=text.slice(0,r.offset)+r.before+text.slice(r.offset+r.after.length);}
 eq("Complete reverse source reconstruction",text,I.parent_source);
 eq("Added original37 reader is exact whole region",V.regions.find(r=>r.label==="new complete original37 eighteen-copy reader")?.after,I.added37+"\n const savedRestored=[...restored];");
 const old=JSON.parse(JSON.stringify(I.parent_plan)),pi=I.plan_inverse;
 eq("Plan inverse parent",pi.parent,I.pins.parent_plan);eq("Plan inverse current",pi.current,I.pins.plan);
 eq("Plan original key order",Object.keys(old),pi.key_order_before);
 eq("Plan final key order",Object.keys(P),pi.key_order_after);
 eq("Exact changed plan fields",pi.fields.length,30);
 for(const f of pi.fields){eq("Plan field presence "+f.key,Object.hasOwn(old,f.key),f.had_before);if(f.had_before)eq("Plan prior field "+f.key,old[f.key],f.before);if(f.had_after)old[f.key]=f.after;else delete old[f.key];}
 eq("Whole forward plan reconstruction",old,P);
 for(const f of [...pi.fields].reverse()){eq("Plan reverse field presence "+f.key,Object.hasOwn(old,f.key),f.had_after);if(f.had_after)eq("Plan current field "+f.key,old[f.key],f.after);if(f.had_before)old[f.key]=f.before;else delete old[f.key];}
 eq("Whole reverse plan reconstruction",old,I.parent_plan);
 eq("Plan frozen triple",P.frozen,I.freeze.frozen);
 eq("Plan exact five-field freeze",P.current_control_review.freeze,I.pins.freeze);
 eq("Current manifest pin",P.manifest,I.pins.manifest);eq("Current selection pin",P.selection,I.pins.selection);
 eq("Exact inherited source/type limits",P.limits,I.parent_plan.limits);eq("Exact manifest limits",P.limits,M.limits);
 eq("Exact inherited runtime",P.runtime,I.parent_plan.runtime);eq("Exact inherited SDK modules",P.official_sdk_modules,I.parent_plan.official_sdk_modules);
 eq("Manifest declared counts",P.counts,M.counts);eq("Selected fresh count",P.targets.length,10);
 eq("Selected full public types",P.targets.reduce((s,t)=>s+t.driver.public_type_count,0),20);
 eq("Selected ordered audits",P.targets.reduce((s,t)=>s+t.ordered_audits.length,0),17);
 eq("Selected source bytes",P.targets.reduce((s,t)=>s+t.source.bytes,0),86723);
 eq("Selected driver bytes",P.targets.reduce((s,t)=>s+t.driver.source.bytes,0),36123);
 eq("Root owner checks zero findings",I.owner_checks.findings,[]);eq("Root owner checks exact comparisons",I.owner_checks.comparisons,1030);
 const targets=M.build_order.filter(t=>t.role==="new_guard_source");
 eq("Manifest selected ten",targets.length,10);
 for(let j=0;j<10;j++){const a=P.targets[j],b=targets[j];eq("Current target index "+j,a.index,j);for(const k of ["module","source","relative_source","imports"])eq("Current target "+j+" "+k,a[k],b[k]);eq("Current target driver "+j,a.driver,b.public_type_audit);eq("Current target audit "+j,a.ordered_audits,b.audits);eq("Current target literal audit "+j,a.literal_ordered_audits,b.literal_ordered_audits);eq("Current source API "+j,a.source_api,b.author_api);eq("Current source peer "+j,a.closed_source_peer,b.independent_peer);}
 eq("Current980 identity",P.current_consumption_context,I.pins.current980);
 eq("Current37 authority snapshot",P.guard37_consumption_snapshot,M.guard37_consumption_snapshot);
 eq("Current37 descriptor",A.descriptor,M.adopted_guard37_descriptor);eq("Current37 helper",A.helper,M.adopted_guard37_helper);
 eq("Current owner graph",P.current38_source_owner.graph,I.pins.dependencies);eq("Current owner ledger",P.current38_source_owner.owner,I.pins.owner);
 eq("Preserved old38 carrier contract",P.omission_contract,I.parent_plan.omission_contract);
 eq("Preserved old carrier catalogue",P.prior_carrier_catalog,I.parent_plan.prior_carrier_catalog);
 for(const k of ["providers","normalize_saved_qualification","adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","adopted_guard30","adopted_guard31","adopted_guard32","adopted_guard34","adopted_guard36"])eq("Literal inherited provider part "+k,P[k],I.parent_plan[k]);
 const all=[...P.providers,...[25,26,27,28].map(n=>P["adopted_guard"+n].provider),...P.saved_affine.providers,...[30,31,32,34,36,37].flatMap(n=>P["adopted_guard"+n].providers)];
 eq("Exact restored module order",all.map(x=>x.module),I.actual77.providers.map(x=>x.module));
 eq("Restored provider total",all.length,77);eq("Restored unique modules",new Set(all.map(x=>x.module)).size,77);
 for(let j=0;j<all.length;j++){const a=all[j],b=I.actual77.providers[j];eq("Actual qualified source "+j,a.source,b.source);eq("Actual qualified object "+j,a.object,b.object);}
 eq("Whole original37 descriptor providers",A.providers,I.descriptor.providers);
 eq("Descriptor whole prior actual adoption",I.descriptor.expected_original_adoption,I.adoption);
 eq("Descriptor whole original custody",I.descriptor.expected_root_custody,I.custody);
 eq("Original37 original observation",A.observation,I.pins.observation37);
 eq("Original37 actual consumed partition",A.original_partition.consumed,I.adoption.consumed);
 eq("Original37 actual uninvoked partition",A.original_partition.uninvoked_sources,[]);
 eq("Original37 provider count",A.providers.length,18);
 for(let j=0;j<18;j++){const a=A.providers[j],b=I.adoption.source_and_type_admissions[j];for(const k of ["module","source","object","driver"])eq("Original37 actual admission "+j+" "+k,a[k],b[k]);eq("Original37 shifted index "+j,a.index,59+j);eq("Original37 original index "+j,a.original_index,j);eq("Original37 original type count "+j,a.public_type_count,b.public_types);eq("Original37 original ordered audits "+j,a.ordered_audits,b.ordered_type_audits);eq("Original37 zero new type credit "+j,a.qualification.new_public_type_credit,0);eq("Original37 object original inventory "+j,I.inventory.files.find(x=>x.path===a.original_object_member.path)?.pin,a.object);}
 eq("Original37 object byte total",A.providers.reduce((s,p)=>s+p.object.bytes,0),9004424);
 eq("Current77 complete object byte total",all.reduce((s,p)=>s+p.object.bytes,0),47937200);
 eq("Schema exact source",I.schema.current_source,I.pins.source);
 eq("Schema exact plan",I.schema.expected_plan,I.pins.plan);
 eq("Schema entry",I.schema.entry_point,"observeOriginalGuard38(planRaw,input,readMember)");
 eq("Schema source count",I.schema.current_scope.targets,10);eq("Schema provider count",I.schema.current_scope.providers,77);
 eq("Schema current full type count",I.schema.current_scope.full_public_types,20);eq("Schema current audits",I.schema.current_scope.ordered_audits,17);
 eq("Schema current source IDs",I.schema.current_scope.excluded_source_ids,980);
 eq("Schema old omission count",I.schema.current_scope.old38_omission_payloads,38);
 eq("Schema every additional object emitted",I.schema.current_scope.additional_fully_emitted_saved_objects,39);
 ok("Fixed plan pin embedded in source",I.source.includes("const pp="+JSON.stringify(I.pins.plan)+";"));
 ok("New reader fails closed on shared authority findings",I.added37.includes("const sharedOK=findings.length===additionalBefore"));
 ok("New provider readiness requires all bytes and zero local findings",I.added37.includes("if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);"));
 ok("New objects cannot use inherited omission witnesses",I.added37.includes("!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path)"));
 ok("Both original audit streams read completely",I.added37.includes('["source","type"]')||I.added37.includes('[["source",source0],["type",type0]]'));
 ok("New reader asserts final provider count",I.added37.includes("restored.length===77&&ready.size===77"));
 let parsed=false;try{parsed=typeof new Function(I.source+";return observeOriginalGuard38;")()==="function";}catch(e){checks.push({label:"Observer syntax detail",ok:false,detail:String(e)});}ok("Whole observer JavaScript parses without observer invocation",parsed);
 return {schema:"P196_GUARD38_ROOT_OBSERVER_STATIC_REVIEW_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),execution:{actual_observer_invocations:0,source_or_type_invocations:0,old_endpoint_requests:0}};
}
