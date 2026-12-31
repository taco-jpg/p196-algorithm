function reviewFlatPredecessor(I,H){
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),same=(name,x,y)=>check(name,H.equal(x,y));
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 const options=s=>s.match(/^set_option [^\n]+$/gm)||[];
 const declRx=/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm;
 const head=d=>{const b=d.full_declaration;let n=d.kind==="structure"||d.kind==="inductive"?b.indexOf(" where"):d.kind==="theorem"||d.kind==="lemma"?b.indexOf(":= by"):b.indexOf(":=");if(n<0&&d.kind!=="theorem"&&d.kind!=="lemma")n=b.search(/\n\s*\|/);return n<0?null:b.slice(0,n).trimEnd();};
 const A=I.api,units=[...A.providers,...A.subjects],byModule=new Map(units.map(s=>[s.module,s]));
 for(const key of Object.keys(I.pins))same("input."+key+".full_pin",H.textPin(I.raw[key]),I.pins[key]);
 same("parent_api.full_pin",H.textPin(I.raw.parent_api),A.parent_odd_api);
 same("subject.pure.source_text",A.subjects[0].source_text,I.raw.pure);
 same("subject.actual.source_text",A.subjects[1].source_text,I.raw.actual);
 check("modules.unique",byModule.size===units.length);
 for(const u of units){
  same("source."+u.module,H.textPin(u.source_text),u.source);
  same("imports."+u.module,imports(u.source_text),u.imports);
  const gn=A.graph.nodes.find(n=>n.module===u.module);check("graph.node.exists."+u.module,!!gn);
  if(gn){same("graph.node.source."+u.module,gn.source,u.source);same("graph.node.object."+u.module,gn.object??null,u.object??null);same("graph.node.status."+u.module,gn.status,u.status);}
 }
 for(const s of A.subjects){
  same("options."+s.module,options(s.source_text),s.options);
  const auditCommands=s.source_text.match(/^#print axioms [^\n]+$/gm)||[];
  same("audit.commands."+s.module,auditCommands,s.audits.map(a=>a.command));
  same("audit.labels."+s.module,s.audits.map(a=>a.name),auditCommands.map(c=>s.module+"."+c.slice("#print axioms ".length)));
  const names=[...s.source_text.matchAll(declRx)].map(m=>({name:m[3],kind:m[2],start:m.index}));
  same("declaration.inventory."+s.module,names,A.own_declarations.filter(d=>d.module===s.module).map(d=>({name:d.name,kind:d.kind,start:d.start_utf16})));
  check("no_admission_or_execution."+s.module,!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b/.test(s.source_text)&&!/^axiom\s/m.test(s.source_text));
 }
 for(const [kind,rows] of [["own",A.own_declarations],["contract",A.contracts]])for(const d of rows){
  const u=byModule.get(d.module),n=kind+"."+d.qualified_name;check(n+".provider",!!u);if(!u)continue;
  same(n+".source",d.source,u.source);
  same(n+".exact_extent",u.source_text.slice(d.start_utf16,d.start_utf16+d.full_declaration.length),d.full_declaration);
  same(n+".header",head(d),d.full_header);
  same(n+".header_hash",H.textPin(d.full_header),d.header_identity);
  same(n+".declaration_hash",H.textPin(d.full_declaration),d.declaration_identity);
  check(n+".starts_at_declaration",d.full_declaration.startsWith((d.modifier?d.modifier+" ":"")+d.kind+" "+d.name));
 }
 const parent=byModule.get("P196.OriginalArithmeticGuard.OddNearFullEntry");
 same("parent.exact_source",parent.source,I.parent_api.subject.source);same("parent.exact_body",parent.source_text,I.parent_api.subject.source_text);
 for(const p of A.providers.filter(p=>p.object)){
  const old=I.parent_api.whole_provider_sources.find(x=>x.module===p.module);check("accepted."+p.module+".prior_binding",!!old);
  if(old){same("accepted."+p.module+".source",p.source,old.source);same("accepted."+p.module+".object",p.object,old.object);same("accepted."+p.module+".body",p.source_text,old.source_text);same("accepted."+p.module+".guard4",p.exact_guard4_binding,old.exact_guard4_binding);}
  const row=I.guard5_cache.restored_rows.find(x=>x.module===p.module);check("accepted."+p.module+".guard5_restored",!!row);
  if(row){same("accepted."+p.module+".guard5_row",row,p.current_guard5_binding);same("accepted."+p.module+".guard5_source",row.source,p.source);same("accepted."+p.module+".guard5_object",row.object,p.object);check("accepted."+p.module+".no_reentry",row.provider_compiler_invocations===0&&row.source_compiler_invocations===0);}
 }
 const es=units.flatMap(u=>u.imports.map(to=>({from:u.module,to,kind:to==="Std"?"SDK":"project"})));
 same("graph.complete_literal_edges",A.graph.edges,es);check("graph.all_project_imports_present",es.filter(e=>e.kind==="project").every(e=>byModule.has(e.to)));
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const e of es.filter(e=>e.from===m&&e.kind==="project"))visit(e.to);}
 A.subjects.forEach(s=>visit(s.module));check("graph.no_unreachable_nodes",reached.size===units.length);
 same("boundary.counts",A.boundary,{actual_pass_suppliers:10,guard6_pending_suppliers:1,own_uncompiled_sources:2,total_modules:13,project_edges:14,SDK_edges:1});
 same("counts.own",A.counts.own_declarations,8);same("counts.theorems",A.counts.own_theorems,7);same("counts.structures",A.counts.own_structures,1);same("counts.audits",A.counts.ordered_audits,7);
 same("counts.bytes",A.counts.source_bytes,A.subjects.reduce((n,s)=>n+s.source.bytes,0));
 const pi=I.pure_inverse,ai=I.actual_inverse;
 same("pure_inverse.before_pin",H.textPin(pi.complete_before),pi.parent);same("pure_inverse.after_pin",H.textPin(pi.complete_after),pi.current);
 same("pure_inverse.before",pi.complete_before,A.old_source);same("pure_inverse.before_api_pin",pi.parent,A.old_pin);same("pure_inverse.after",pi.complete_after,I.raw.pure);
 let p=pi.complete_before;
 for(const [j,o] of pi.operations.entries()){check("pure_inverse.forward_unique."+j,p.split(o.before).length===2);p=p.replace(o.before,o.after);}
 same("pure_inverse.forward_whole",p,pi.complete_after);
 for(const [j,o] of [...pi.operations].reverse().entries()){check("pure_inverse.reverse_unique."+j,p.split(o.after).length===2);p=p.replace(o.after,o.before);}
 same("pure_inverse.reverse_whole",p,pi.complete_before);
 same("actual_inverse.empty_before",ai.before,"");same("actual_inverse.after",ai.after,I.raw.actual);same("actual_inverse.current",ai.current,H.textPin(I.raw.actual));
 let ac=ai.before;
 for(const [j,o] of ai.operations.entries()){same("actual_inverse.forward_old_span."+j,ac.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);ac=ac.slice(0,o.offset_utf16)+o.insert+ac.slice(o.offset_utf16+o.remove.length);}
 same("actual_inverse.forward_whole",ac,ai.after);
 for(const [j,o] of [...ai.operations].reverse().entries()){same("actual_inverse.reverse_new_span."+j,ac.slice(o.offset_utf16,o.offset_utf16+o.insert.length),o.insert);ac=ac.slice(0,o.offset_utf16)+o.remove+ac.slice(o.offset_utf16+o.insert.length);}
 same("actual_inverse.reverse_whole",ac,ai.before);
 const oldHeader=pi.complete_before.slice(pi.complete_before.indexOf("theorem flat_center_predecessor"),pi.complete_before.indexOf("\n#print axioms")).trimEnd();
 same("pure.original_center_theorem_unchanged",A.own_declarations[0].full_declaration,oldHeader);
 const caller=A.own_declarations.find(d=>d.name==="closed_safe_guarded_flat_predecessor"),oldCaller=A.contracts.find(d=>d.name==="closed_safe_guarded_two_step_odd_collar");
 same("caller.original_hypothesis_prefix",caller.full_header.slice(caller.full_header.indexOf("{N : Nat}"),caller.full_header.indexOf("\n    (hFirst")),oldCaller.full_header.slice(oldCaller.full_header.indexOf("{N : Nat}"),oldCaller.full_header.indexOf(" :\n    let r")));
 check("caller.only_added_first_flat_hypothesis",caller.full_header.includes("(hFirst : carry q L = 0)"));
 check("caller.same_parent_application",caller.full_declaration.includes("M hc hs q L m ha hAccept hGuard hm hWidth hRun"));
 check("caller.same_stock_join",caller.full_declaration.includes("p'.stock (m - 2) (by omega) (by omega)"));
 check("caller.no_fresh_row_or_carry_witness",!/\b(?:Classical\.choose|choose|Fin\.ofNat)\b/.test(caller.full_declaration));
 const st=A.own_declarations.find(d=>d.kind==="structure"),fields=[...st.full_declaration.matchAll(/^  ([a-z_]+)\s*:/gm)].map(m=>m[1]);
 same("profile.fields",fields,["prior","next_flat","center_low","inner_low","predecessor_word","guarded","terminal_word","inner_cut","inner_balance","last_coefficient","last_cut","selected_center_cut"]);
 for(const k of Object.keys(I.author_inputs))same("author_inputs."+k,I.author_inputs[k],k==="pure_inverse"?pi:k==="actual_inverse"?ai:A[k]);
 check("author_checks.consistent",I.author_checks.count===I.author_checks.checks.length&&I.author_checks.failures.length===0);same("author.count",I.author_checks.count,A.counts.static_comparisons);
 for(const [key,pin] of Object.entries(I.index))if(pin&&typeof pin==="object"&&pin.git_blob&&I.pins[key])same("index."+key,pin,I.pins[key]);
 check("map.unique_paths",new Set(I.map.entries.map(e=>e.path)).size===I.map.entries.length);same("map.count",I.map.entry_count,I.map.entries.length);
 for(const e of I.map.entries){const pin=Object.values(I.pins).find(p=>p.git_blob===e.sha);check("map.bound."+e.path,!!pin);if(pin)same("map.pin."+e.path,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256},pin);}
 same("append.base_map",I.append.base_map,I.pins.map);same("append.total",I.append.total_entries,I.map.entries.length+I.append.entries.length);
 const rejected=I.guard6_batch.results.find(r=>r.module===parent.module);
 check("current_parent.measured_rejected",rejected?.status==="REJECTED"&&rejected.original.exit_code===1&&rejected.usable_fresh_object===false);
 same("current_parent.exact_rejected_source",rejected?.source,parent.source);same("current_parent.exact_stdout",{bytes:I.pins.guard6_diagnostics.bytes,sha256:I.pins.guard6_diagnostics.sha256},rejected?.original.stdout);
 check("current_parent.no_acceptance",rejected.original.adoptable_object===false);check("current_parent.original_single_entry",rejected.original.original_invocations===1);check("current_parent.required_failure_not_hidden",I.raw.guard6_diagnostics.includes("sorryAx"));
 return {schema:"P196_ODD_COLLAR_FLAT_PREDECESSOR_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failures:checks.filter(c=>!c.ok),source_execution:0,finite_enumeration:0,provider_execution:0};
}
