function checkSmallOdd(H,I){
 const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const a=I.api,s=I.source,mod="P196.OriginalArithmeticGuard.SmallOddEntryExclusion";
 const ownNames=["upper_zero_stock_recorded","provenance_terminal_accepted","provenance_three_pairs_flat","provenance_special_five_pairs_flat","provenance_odd_growing_stock_lower","provenance_special_growing_stock_lower"],publicNames=ownNames.slice(2);
 const audits=t=>[...t.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),imports=t=>[...t.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),ws=t=>t.replace(/\s+/g," ").trim(),edges=e=>e.map(x=>JSON.stringify(x)).sort();
 eq("exact successor source",H.textPin(s),I.pins.source);eq("historical original source",H.textPin(I.before),I.beforePin);
 eq("repair inverse complete old source",I.repair.before_text,I.before);eq("repair inverse complete new source",I.repair.after_text,s);
 eq("repair before pin",I.repair.before,I.beforePin);eq("repair after pin",I.repair.after,I.pins.source);
 eq("eight exact replacement count",I.repair.exact_replacements,8);
 eq("eight explicit predicate unfolds",(s.match(/by unfold RecordedHit; decide/g)||[]).length,8);
 eq("whole reverse reconstruction",s.replaceAll("by unfold RecordedHit; decide","by decide"),I.before);
 const expected=I.before.replaceAll("by decide⟩","by unfold RecordedHit; decide⟩").replace("(by decide : RecordedHit 9 5 1 11)","(by unfold RecordedHit; decide : RecordedHit 9 5 1 11)");
 eq("whole forward reconstruction",s,expected);
 eq("literal parity proof unchanged",(s.match(/growing_caps \(by decide\) hG/g)||[]).length,1);
 eq("current API source",a.subject.source,I.pins.source);eq("current API full text",a.subject.source_text,s);eq("current module",a.subject.module,mod);
 eq("exact two imports",imports(s),["P196.OriginalArithmeticGuard.CanonicalGrowingEntry","P196.OriginalArithmeticGuard.GrowingCollarFiniteBad"]);
 eq("API import binding",a.subject.imports,imports(s));eq("six declarations",a.own_declarations.map(d=>d.name),ownNames);
 eq("four ordered source audits",audits(s),publicNames);eq("four qualified API audits",a.ordered_audits,publicNames.map(n=>mod+"."+n));
 ck("no source evaluator or placeholders",!/(^|\n)\s*(#eval|axiom |opaque )|\b(sorry|admit|native_decide)\b/.test(s));
 for(const d of a.own_declarations){const current=I.own.find(r=>r.name===d.name),old=I.oldOwn.find(r=>r.name===d.name);
 eq("complete current header "+d.name,d.full_header,current?.full_header);eq("unchanged original header "+d.name,d.full_header,old?.full_header);
 eq("exact declaration interval "+d.name,d.full_declaration,s.slice(d.source_start_utf16,d.source_end_utf16));eq("header hash "+d.name,H.textPin(d.full_header),d.header_identity);
 eq("declaration hash "+d.name,H.textPin(d.full_declaration),d.declaration_identity);eq("declaration source "+d.name,d.source,I.pins.source);
 eq("declaration qualified name "+d.name,d.qualified_name,mod+"."+d.name);
 if(!["upper_zero_stock_recorded","provenance_special_five_pairs_flat"].includes(d.name))eq("unchanged other body "+d.name,current?.full_declaration,old?.full_declaration);
 }
 eq("same complete driver as original",I.driver,I.oldDriver);eq("exact driver pin",H.textPin(I.driver),I.pins.driver);
 eq("inverse driver binding",I.repair.unchanged_driver,I.pins.driver);eq("API driver complete text",a.public_type_audit.source_text,I.driver);eq("API driver pin",a.public_type_audit.source,I.pins.driver);
 eq("four driver audits",audits(I.driver),a.ordered_audits);eq("driver source import",imports(I.driver),[mod]);
 ck("child namespace retains nearest arithmetic Word",I.driver.includes("namespace "+mod));ck("driver noncomputable section",I.driver.includes("noncomputable section"));
 const examples=[...I.driver.matchAll(/^example\b[\s\S]*?(?=\nexample\b|\nend\b)/gm)].map(m=>m[0].trim());eq("actual driver example count",examples.length,4);
 for(let k=0;k<4;k++){const d=a.own_declarations.find(x=>x.name===publicNames[k]),ex=examples[k],cut=ex.indexOf(":=");
 eq("full imported type "+d.name,ws(ex.slice(0,cut)),ws(d.full_header.replace(/^theorem\s+\S+/,"example")));
 ck("exact driver target "+d.name,new RegExp("^"+d.name+"(?:\\s|$)").test(ex.slice(cut+2).trim()));}
 const by=new Map(I.closure.modules.map(u=>[u.module,u])),ref=new Map(I.referenceSources.map(u=>[u.module,u]));
 eq("32 whole sources",by.size,32);eq("exact reference module set",[...by.keys()].sort(),[...ref.keys()].sort());
 eq("whole source closure pin",a.complete_source_closure.container,I.pins.closure);eq("closure JSON path",a.complete_source_closure.json_path,["modules"]);eq("closure count binding",a.complete_source_closure.module_count,32);
 const project=[],sdk=[];
 for(const u of I.closure.modules){const r=ref.get(u.module);eq("whole UTF8 source "+u.module,H.textPin(u.source_text),u.source);
 eq("retained exact source identity "+u.module,u.source,r?.source);eq("retained full source bytes "+u.module,u.source_text,r?.source_text);
 eq("literal imports "+u.module,u.imports,imports(u.source_text));for(const dep of imports(u.source_text))(by.has(dep)?project:sdk).push([u.module,dep]);}
 eq("43 exact project edges",project.length,43);eq("complete project edge set",edges(project),edges(a.graph.project_edges));eq("exact SDK edge",sdk,[["P196.Foundations.LychrelDigitSums","Std"]]);eq("SDK API binding",a.graph.sdk_edges,sdk);
 eq("topological node set",a.graph.topological_order.slice().sort(),[...by.keys()].sort());ck("topological dependency order",project.every(([u,v])=>a.graph.topological_order.indexOf(v)<a.graph.topological_order.indexOf(u)));
 eq("no missing graph nodes",a.graph.missing,[]);eq("no cycles",a.graph.cycles,[]);
 eq("24 direct contracts",a.direct_defining_contracts.length,24);ck("distinct direct contract names",new Set(a.direct_defining_contracts.map(d=>d.qualified_name)).size===24);
 for(const d of a.direct_defining_contracts){const u=by.get(d.module);eq("direct source pin "+d.qualified_name,d.source,u?.source);eq("direct exact source interval "+d.qualified_name,d.full_declaration,u?.source_text.slice(d.source_start_utf16,d.source_end_utf16));ck("direct header is literal "+d.qualified_name,d.full_declaration.startsWith(d.full_header));eq("direct header identity "+d.qualified_name,H.textPin(d.full_header),d.header_identity);eq("direct defining bytes identity "+d.qualified_name,H.textPin(d.full_declaration),d.declaration_identity);}
 eq("27 actual PASS provider rows",a.current_provider_catalogue.length,27);eq("exact admitted provider module set",a.current_provider_catalogue.map(p=>p.module).sort(),I.providerRows.map(p=>p.module).sort());ck("unique admitted provider modules",new Set(a.current_provider_catalogue.map(p=>p.module)).size===27);
 for(const p of a.current_provider_catalogue){const r=I.providerRows.find(x=>x.module===p.module);eq("retained actual source pin "+p.module,p.source,r?.source);eq("retained actual object pin "+p.module,p.object,r?.object);eq("current compact PASS label "+p.module,p.status,"ACTUAL_PASS_COPIED_NO_REPLAY");ck("baseline actual PASS authority "+p.module,typeof r?.status==="string"&&r.status.includes("PASS"));eq("current source join "+p.module,p.source,by.get(p.module)?.source);}
 eq("four pending parents",a.current_pending_prerequisites.length,4);
 for(const p of a.current_pending_prerequisites){eq("pending exact body "+p.module,p.source,ref.get(p.module)?.source);eq("pending not promoted "+p.module,p.status,"SOURCE_ONLY_UNCOMPILED");}
 eq("pending module set",a.current_pending_prerequisites.map(p=>p.module).sort(),["P196.OriginalArithmeticGuard.OddNearFullAllParity","P196.OriginalArithmeticGuard.EvenCollarFamily","P196.OriginalArithmeticGuard.CanonicalGrowingEntry","P196.OriginalArithmeticGuard.GrowingCollarFiniteBad"].sort());
 eq("current inverse binding",a.whole_inverse,I.pins.repair_inverse);eq("current work binding",a.work,I.pins.work);eq("current author checks binding",a.checks,I.pins.author_checks);
 eq("current author check count",I.authorChecks.checks.length,139);eq("declared author comparison count",I.authorChecks.comparisons,139);ck("current author rows all pass",I.authorChecks.checks.every(r=>r.pass===true));
 eq("current own outcome",a.status,"SOURCE_ONLY_UNCOMPILED");eq("source execution zero",a.source_execution,0);eq("provider replay zero",a.provider_replay,0);
 eq("no canonical acceptance inference",a.scope.canonical_acceptance_inferred,false);eq("no fresh finite paths",a.scope.new_finite_paths,0);eq("no finite search",a.scope.finite_search,0);eq("global target open",a.scope.global_P196,"OPEN");
 const namesToKeys={"SmallOddEntryExclusion.lean":"source","PUBLIC_TYPES.lean":"driver","SOURCE_CLOSURE.json":"closure","WHOLE_INVERSE.json":"repair_inverse","WORK.json":"work","CHECKS.json":"author_checks","COMPLETE_API.json":"api","INDEX.json":"index"};
 eq("eight author placements",I.map.length,8);ck("unique author paths",new Set(I.map.map(p=>p.path)).size===8);
 for(const e of I.map){const name=e.path.split("/").pop(),p=I.pins[namesToKeys[name]];eq("placement full pin "+name,e.pin,p);eq("placement Git ID "+name,e.sha,p?.git_blob);eq("placement regular mode "+name,e.mode,"100644");eq("placement blob type "+name,e.type,"blob");}
 for(const key of ["source","driver","api","closure","work"])eq("index "+key,I.index[key],I.pins[key]);eq("index inverse",I.index.inverse,I.pins.repair_inverse);eq("index checks",I.index.checks,I.pins.author_checks);
 return {schema:"P196_SMALL_ODD_ENTRY_DISTINCT_CHECKS_V1",comparison_count:rows.length,failed_count:rows.filter(r=>!r.pass).length,checks:rows,source_execution:0,finite_certificate_evaluation:0,provider_replay:0,ref_actions:0};
}