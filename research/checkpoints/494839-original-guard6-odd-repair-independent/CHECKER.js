function reviewOddRepair(I,H){
const {api:a,inverse:inv,old_api:old,source:src}=I,checks=[],C=(name,ok)=>checks.push({name,ok:!!ok}),E=(name,x,y)=>C(name,H.equal(x,y));
const trimDoc=s=>{let b=s.trimEnd();while(b.endsWith("-/")){const k=b.lastIndexOf("\n/--");if(k<0)break;b=b.slice(0,k).trimEnd();}return b;};
E("inverse.current_pin",H.textPin(src),inv.current);E("inverse.prior_pin",H.textPin(inv.old_source),inv.prior);E("inverse.old_complete",inv.old_source,old.subject.source_text);E("inverse.new_complete",inv.new_source,src);
let f=inv.old_source;for(const [i,o]of inv.operations.entries()){C("inverse.forward_unique."+i,f.split(o.old).length===2);f=f.replace(o.old,o.new);}E("inverse.forward_whole",f,src);
for(const [i,o]of [...I.precise_inverse.operations].reverse().entries()){E("inverse.reverse_exact_span."+i,f.slice(o.offset_utf16,o.offset_utf16+o.insert.length),o.insert);f=f.slice(0,o.offset_utf16)+o.remove+f.slice(o.offset_utf16+o.insert.length);}E("inverse.reverse_whole",f,inv.old_source);
E("source.same_imports",src.match(/^import .*$/gm),inv.old_source.match(/^import .*$/gm));E("source.same_options",src.match(/^set_option .*$/gm),inv.old_source.match(/^set_option .*$/gm));E("source.same_audits",src.match(/^#print axioms .*$/gm),inv.old_source.match(/^#print axioms .*$/gm));C("source.no_admissions",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
E("api.subject_source",a.subject.source,H.textPin(src));E("api.subject_body",a.subject.source_text,src);E("api.subject_imports",a.subject.imports,[...src.matchAll(/^import (.*)$/gm)].map(m=>m[1]));
E("api.inventory_names",a.own_declarations.map(d=>d.name),old.own_declarations.map(d=>d.name));E("api.own_count",a.own_declarations.length,28);E("api.audits",a.audits,old.audits);
let unchanged=0;
for(const d of a.own_declarations){const n=d.name,prior=old.own_declarations.find(p=>p.name===n);
 E("header."+n,d.full_header,prior.full_header);E("declaration.source."+n,d.source,a.subject.source);
 E("declaration.extent."+n,src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
 E("declaration.header_hash."+n,H.textPin(d.full_header),d.header_identity);E("declaration.body_hash."+n,H.textPin(d.full_declaration),d.declaration_identity);
 const pos=d.kind==="structure"?d.full_declaration.indexOf(" where"):d.kind==="theorem"?d.full_declaration.indexOf(":= by"):d.full_declaration.indexOf(":=");
 E("declaration.full_header."+n,d.full_declaration.slice(0,pos).trimEnd(),d.full_header);
 if(!["ofFn_stock_last","growing_odd_nearfull_pairs"].includes(n)){E("unchanged_math_body."+n,trimDoc(d.full_declaration),trimDoc(prior.full_declaration));unchanged++;}
}
E("count.unchanged_bodies",unchanged,26);E("api.provider_whole_sources",a.whole_provider_sources,old.whole_provider_sources);E("api.direct_contracts",a.direct_defining_contracts,old.direct_defining_contracts);E("api.original_guard4_evidence",a.original_guard4_evidence,old.original_guard4_evidence);
E("api.graph_edges",a.graph.edges,old.graph.edges);E("api.graph_other_nodes",a.graph.nodes.slice(0,-1),old.graph.nodes.slice(0,-1));E("api.graph_old_subject_historical_source",a.graph.nodes.at(-1).source,inv.prior);C("api.graph_requires_explicit_current_overlay",!H.equal(a.graph.nodes.at(-1).source,a.subject.source));
E("api.inverse_pin",a.whole_inverse,I.inverse_pin);E("api.prior_api",a.prior_api,I.old_api_pin);
E("measured.stdout_pin",H.textPin(I.stdout),inv.diagnostics);
const original=I.batch.results.find(r=>r.module===a.subject.module);E("measured.rejected_source",original.source,inv.prior);E("measured.status",original.status,"REJECTED");C("measured.non_adoptable",original.usable_fresh_object===false&&original.original.adoptable_object===false);E("measured.stdout",{bytes:inv.diagnostics.bytes,sha256:inv.diagnostics.sha256},original.original.stdout);
C("measured.ofFn_goal",I.stdout.includes("⊢ [q ↑0] = [q 0]"));C("measured.private_error",I.stdout.includes("invalid field notation, identifier or numeral expected"));
const syntax=a.syntax_extensions[0].source_text;C("syntax.exact_unique_source",src.split(syntax).length===2);E("syntax.macro_count",[...syntax.matchAll(/^local macro /gm)].length,2);E("syntax.mkIdent_count",[...syntax.matchAll(/Lean\.mkIdent/g)].length,2);E("syntax.Name_num_count",[...syntax.matchAll(/Lean\.Name\.num/g)].length,2);
E("syntax.term_macro_names",[...syntax.matchAll(/^local macro "([^"]+)" : term =>/gm)].map(m=>m[1]),["nearFullGrowingAtOne","nearFullGrowingColumn"]);
for(const [i,b] of a.private_bindings.entries()){
 const prior=old.private_bindings[i],suffix=b.defining_name.split(".");
 E("private.exact_target."+i,b.referenced_name,prior.referenced_name);E("private.exact_provider."+i,b.source,prior.source);E("private.exact_header."+i,b.full_header,prior.full_header);E("private.exact_declaration."+i,b.full_declaration,prior.full_declaration);
 E("private.expected_private_name."+i,b.referenced_name,"_private."+b.defining_module+".0."+b.defining_name);
 C("private.numeric_component."+i,syntax.includes("Lean.Name.num `_private."+b.defining_module+" 0"));
 const block=syntax.split('local macro "'+b.surface_term+'" : term =>')[1]?.split("\nlocal macro")[0];C("private.macro_block_present."+i,!!block);
 if(block){E("private.four_str_components."+i,[...block.matchAll(/"([^"]+)"/g)].map(m=>m[1]),suffix);C("private.mkIdent_exact."+i,block.includes("pure <| Lean.mkIdent <|"));}
 C("private.surface_applied_in_existing_proof."+i,a.own_declarations.find(d=>d.name==="growing_odd_nearfull_pairs").full_declaration.includes(b.surface_term+"\n"));
 C("private.invalid_raw_token_removed."+i,!src.includes(b.referenced_name));
}
const {private:op,meta,prelude,init}=I.official;
C("official.private_name_formula",op.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));C("official.private_header",op.includes("def privateHeader : Name := `_private"));C("official.Name_num_constructor",prelude.includes("| num (pre : Name) (i : Nat)"));C("official.Name_mkNum_alias",prelude.includes("abbrev mkNum (p : Name) (v : Nat) : Name :=\n  Name.num p v"));C("official.mkIdent_raw_Name",meta.includes("def mkIdent (val : Name) : Ident :=\n  ⟨Syntax.ident SourceInfo.none (toString val).toSubstring val []⟩"));C("official.Init_imports_Meta",init.includes("import Init.Meta"));C("source.no_prelude_override",!/^prelude$/m.test(src));
E("precise_inverse.historical_binding",I.precise_inverse.historical_whole_inverse,I.inverse_pin);E("precise_inverse.prior",I.precise_inverse.prior,inv.prior);E("precise_inverse.current",I.precise_inverse.current,inv.current);let pf=inv.old_source;for(const [j,o]of I.precise_inverse.operations.entries()){E("precise_inverse.before_pin."+j,H.textPin(pf),o.before);E("precise_inverse.old_span."+j,pf.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);pf=pf.slice(0,o.offset_utf16)+o.insert+pf.slice(o.offset_utf16+o.remove.length);E("precise_inverse.after_pin."+j,H.textPin(pf),o.after);}E("precise_inverse.forward_whole",pf,src);
return {schema:"P196_GUARD6_ODD_ENTRY_REPAIR_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failures:checks.filter(c=>!c.ok),source_execution:0,finite_evaluation:0};
}
