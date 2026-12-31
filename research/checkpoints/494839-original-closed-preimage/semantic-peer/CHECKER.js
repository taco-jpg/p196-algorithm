function checkPreimageClosure(H,I){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const mod="P196.OriginalForwardImage.PreimageClosure",parent="P196.OriginalForwardImage.Preimage",a=I.api;
 const names=["exact_preimage_closed","same_image_predecessor_accepted","accepted_preimage_has_no_future_bad_chain","original_closed_preimage_normal_form"];
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const ws=s=>s.replace(/\s+/g," ").trim(),edges=e=>e.map(x=>JSON.stringify(x)).sort();
 eq("source complete identity",H.textPin(I.source),I.pins.source);eq("driver complete identity",H.textPin(I.driver),I.pins.driver);
 eq("API complete source",a.subject.source_text,I.source);eq("API source pin",a.subject.source,I.pins.source);eq("API module",a.subject.module,mod);
 eq("one direct parent import",imports(I.source),[parent]);eq("API direct imports",a.subject.imports,[parent]);
 eq("four own declarations",a.own_declarations.map(d=>d.name),names);
 eq("four literal ordered audits",audits(I.source),names);eq("four API audits",a.ordered_audits,names.map(n=>mod+"."+n));
 ck("no source evaluation or placeholder",!/(^|\n)\s*(#eval|axiom |opaque )|\b(sorry|admit|native_decide)\b/.test(I.source));
 for(const d of a.own_declarations){const r=I.own.find(x=>x.name===d.name);
 eq("own full type "+d.name,d.full_header,r?.full_header);
 eq("own exact whole declaration "+d.name,d.full_declaration,I.source.slice(d.source_start_utf16,d.source_end_utf16));
 eq("own source pin "+d.name,d.source,I.pins.source);
 eq("own header identity "+d.name,H.textPin(d.full_header),d.header_identity);
 eq("own declaration identity "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
 eq("own qualified name "+d.name,d.qualified_name,mod+"."+d.name);}
 eq("driver exact API text",a.public_type_audit.source_text,I.driver);eq("driver exact API pin",a.public_type_audit.source,I.pins.driver);
 eq("driver sole import",imports(I.driver),[mod]);eq("driver four audit order",audits(I.driver),a.ordered_audits);
 eq("driver API type count",a.public_type_audit.public_type_count,4);
 ck("driver noncomputable scope",I.driver.includes("noncomputable section"));ck("driver correct child namespace",I.driver.includes("namespace "+mod));
 ck("driver selective arithmetic open",I.driver.includes("open P196.OriginalArithmeticGuard (ready_foldPrefix stepWord_foldPrefix)"));
 const examples=[...I.driver.matchAll(/^example\b[\s\S]*?(?=\nexample\b|\nend\b)/gm)].map(m=>m[0].trim());eq("four real examples",examples.length,4);
 for(let k=0;k<4;k++){const e=examples[k]||"",d=a.own_declarations[k],cut=e.indexOf(":=");
 eq("driver full public type "+d.name,ws(e.slice(0,cut)),ws(d.full_header.replace(/^theorem\s+\S+/,"example")));
 ck("driver exact public target "+d.name,new RegExp("^"+d.name+"(?:\\s|$)").test(e.slice(cut+2).trim()));}
 const by=new Map(I.modules.map(u=>[u.module,u]));
 eq("fourteen complete modules",I.modules.length,14);ck("unique whole module names",by.size===14);
 eq("parent base closure pin",a.complete_source_closure.base_container,I.parentClosurePin);
 eq("parent module array location",a.complete_source_closure.base_json_path,["modules"]);
 eq("base module count",a.complete_source_closure.base_module_count,13);eq("total module count",a.complete_source_closure.module_count,14);
 eq("own inline text locator",a.complete_source_closure.own_inline_json_path,["subject","source_text"]);
 const project=[],sdk=[];
 for(const u of I.modules){eq("whole exact source "+u.module,H.textPin(u.source_text),u.source);
 eq("literal imports "+u.module,u.imports,imports(u.source_text));
 for(const imp of imports(u.source_text))(by.has(imp)?project:sdk).push([u.module,imp]);}
 eq("sixteen project edges",project.length,16);eq("complete API edge set",edges(a.graph.project_edges),edges(project));
 eq("one SDK edge",a.graph.sdk_edges,[["P196.Foundations.LychrelDigitSums","Std"]]);eq("independent SDK edge",sdk,a.graph.sdk_edges);
 eq("complete graph nodes",a.graph.topological_order.slice().sort(),I.modules.map(u=>u.module).sort());
 ck("all dependencies precede importer",project.every(([x,y])=>a.graph.topological_order.indexOf(y)<a.graph.topological_order.indexOf(x)));
 eq("no missing imports",a.graph.missing,[]);eq("no cycles",a.graph.cycles,[]);
 eq("sixteen full defining contracts",a.direct_defining_contracts.length,16);
 ck("unique direct contract names",new Set(a.direct_defining_contracts.map(d=>d.qualified_name)).size===16);
 for(const d of a.direct_defining_contracts){const u=by.get(d.module);
 eq("direct source binding "+d.qualified_name,d.source,u?.source);
 eq("direct exact interval "+d.qualified_name,d.full_declaration,u?.source_text.slice(d.source_start_utf16,d.source_end_utf16));
 ck("direct literal header "+d.qualified_name,d.full_declaration.startsWith(d.full_header));
 eq("direct complete header hash "+d.qualified_name,H.textPin(d.full_header),d.header_identity);
 eq("direct complete body hash "+d.qualified_name,H.textPin(d.full_declaration),d.declaration_identity);}
 eq("twelve actual providers",a.current_provider_catalogue.length,12);
 for(const p of a.current_provider_catalogue){const r=I.providerRows.find(x=>x.module===p.module);
 eq("unchanged actual provider row "+p.module,p,r);eq("provider whole source pin "+p.module,p.source,by.get(p.module)?.source);}
 eq("one pending external source",a.current_pending_prerequisites.length,1);
 const pending=a.current_pending_prerequisites[0];
 eq("pending source module",pending.module,parent);eq("pending exact source",pending.source,I.parentSourcePin);eq("pending exact API",pending.api,I.parentApiPin);eq("parent remains uncompiled",pending.status,"SOURCE_ONLY_UNCOMPILED");
 eq("addition inverse source",I.inverse.after_source,I.pins.source);eq("addition inverse full text",I.inverse.after_source_text,I.source);eq("addition inverse empty before",I.inverse.before_source_text,"");
 eq("parent source unchanged",I.inverse.unchanged_parent,I.parentSourcePin);eq("no existing source changes",I.inverse.existing_source_modifications,0);
 eq("API inverse pin",a.whole_inverse,I.pins.inverse);eq("API work pin",a.work,I.pins.work);eq("API checks pin",a.checks,I.pins.author_checks);
 eq("author checks count",a.checks_count,76);eq("actual author check rows",I.authorChecks.length,76);ck("all author rows pass",I.authorChecks.every(c=>c.pass===true));
 eq("new source uncompiled",a.status,"SOURCE_ONLY_UNCOMPILED");eq("source execution zero",a.source_execution,0);eq("provider replay zero",a.provider_replay,0);
 eq("Closed claim explicit",a.scope.proves_Closed_new_DFA,true);eq("Safe claim absent",a.scope.proves_Safe_new_DFA,false);eq("global target open",a.scope.global_P196,"OPEN");
 const mapping={"PreimageClosure.lean.txt":"source","PublicTypes.lean.txt":"driver","API.json":"api","WHOLE_INVERSE.json":"inverse","WORK.json":"work","CHECKS.json":"author_checks","INDEX.json":"index"};
 eq("seven author placements",I.map.length,7);ck("unique placement paths",new Set(I.map.map(e=>e.path)).size===7);
 for(const e of I.map){const name=e.path.split("/").pop();eq("exact placement path "+name,e.path,I.index.root+"/"+name);eq("exact placement SHA "+name,e.sha,I.pins[mapping[name]]?.git_blob);eq("regular blob mode "+name,e.mode,"100644");eq("blob type "+name,e.type,"blob");}
 for(const key of ["source","driver","api","inverse","work"])eq("index binding "+key,I.index[key],I.pins[key]);eq("index checks",I.index.checks,I.pins.author_checks);
 eq("index four types",I.index.public_types,4);eq("index four audits",I.index.audits,4);
 return {schema:"P196_PREIMAGE_CLOSURE_DISTINCT_CHECKS_V1",comparison_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,source_execution:0,provider_replay:0,finite_certificate_evaluation:0,ref_actions:0};
}