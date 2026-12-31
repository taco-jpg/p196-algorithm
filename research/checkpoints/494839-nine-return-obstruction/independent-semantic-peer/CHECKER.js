function returnObstructionPeer(x,H){
 const checks=[];const ck=(name,p)=>checks.push({name,pass:!!p});const eq=H.equal,id=(s,p)=>{const z=H.textPin(s);return z.git_blob===p.git_blob&&z.bytes===p.bytes&&z.sha256===p.sha256;};
 const a=x.api,s=x.source,d=x.driver;
 ck("source whole identity",id(s,a.subject.source));
 ck("driver whole identity",id(d,a.imported_type_driver.source));
 ck("source embedded literally",a.subject.source_text===s);
 ck("driver embedded literally",a.imported_type_driver.source_text===d);
 ck("one exact import",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),a.subject.imports)&&a.subject.imports.length===1);
 ck("no placeholder native eval or axioms",!/\b(?:sorry|admit|native_decide)\b|^#eval|^\s*(?:axiom|unsafe)\b/m.test(s));
 const names=[...s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 ck("thirteen complete declarations",names.length===13&&eq(names,a.own_declarations.map(z=>z.name)));
 ck("six private helpers",a.own_declarations.filter(z=>z.private).length===6);
 ck("seven full public types",a.public_types.length===7);
 for(const z of a.own_declarations){
  ck("literal declaration "+z.name,s.slice(z.start_utf16,z.end_utf16)===z.whole_declaration);
  ck("full header "+z.name,z.whole_declaration.startsWith(z.header+" := by"));
  ck("header identity "+z.name,id(z.header,z.header_identity));
  ck("declaration identity "+z.name,id(z.whole_declaration,z.declaration_identity));
  ck("complete forall type "+z.name,z.full_type===(z.binders ? "∀ "+z.binders+",\n  "+z.result_type : z.result_type));
 }
 for(const z of a.public_types){
  const own=a.own_declarations.find(y=>y.name===z.name);
  ck("public own contract "+z.name,own&&!own.private&&z.header===own.header&&z.full_type===own.full_type);
  ck("driver full example "+z.name,z.example==="example : "+z.full_type+" :=\n  "+z.qualified_name+"\n"&&d.includes(z.example));
 }
 ck("seven driver examples",(d.match(/^example\b/gm)||[]).length===7);
 ck("noncomputable driver",d.includes("noncomputable section"));
 ck("all Word annotations qualified",!/(?:[:(]|\u2192)\s*Word\b/.test(s+d));
 ck("ordered source audits",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.module+"."+m[1]),a.ordered_audits));
 ck("ordered driver audits",eq([...d.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),a.ordered_audits));
 ck("all seven public theorems audited",eq(a.public_types.map(z=>z.qualified_name),a.ordered_audits));
 ck("full public-types source binding",id(x.types.source_text,x.types.source));
 ck("full public-types driver binding",id(x.types.driver_text,x.types.driver));
 ck("full public-types catalogue equality",eq(x.types.own_declarations,a.own_declarations)&&eq(x.types.public_types,a.public_types));
 const im=x.spelling;ck("initial spelling source identity",id(im.before_text,im.before));ck("current spelling source identity",id(im.after_text,im.after));ck("current spelling source exact",im.after_text===s);ck("ten qualification edits",im.operations.length===10);
 let f=im.before_text;
 for(const[k,e]of [...im.operations].sort((a,b)=>b.before_start_utf16-a.before_start_utf16).entries()){ck("spelling original offset "+k,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);ck("qualification only "+k,e.before==="Word"&&e.after==="Agent107.FoldedTransducer.Word");f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}
 ck("whole spelling forward",f===s);
 for(const[k,e]of [...im.operations].sort((a,b)=>b.after_start_utf16-a.after_start_utf16).entries()){ck("spelling current offset "+k,f.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);f=f.slice(0,e.after_start_utf16)+e.before+f.slice(e.after_start_utf16+e.after.length);}
 ck("whole spelling reverse",f===im.before_text);
 ck("two-file addition inverse",x.addition.operations.length===2&&x.addition.parent_sources_unchanged===true);
 for(const[k,o]of x.addition.operations.entries()){ck("add absent file "+k,o.kind==="add_exact_file"&&o.before===null);ck("added exact identity "+k,id(o.after.utf8,o.after.identity));ck("added exact reviewed text "+k,o.after.utf8===(k===0?s:d));ck("reverse deletes only exact new file "+k,o.inverse==="delete_only_if_exact_after_identity");}
 const texts=new Map(x.closure.nodes.map(n=>[n.module,n.source_text]));
 ck("eighteen whole source modules",texts.size===18);
 ck("no missing imports",x.closure.missing.length===0);
 ck("twenty project edges",x.closure.counts.project_edges===20);
 ck("one SDK import",x.closure.counts.sdk_imports===1);
 for(const n of x.closure.nodes){ck("whole source hash "+n.module,id(n.source_text,n.source));ck("literal imports "+n.module,eq([...n.source_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),n.imports));}
 for(const c of a.direct_defining_contracts){
  const source=texts.get(c.module);
  ck("contract owner "+c.name,typeof source==="string"&&id(source,c.source));
  ck("contract exact extent "+c.name,source.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck("contract literal header "+c.name,c.full_declaration.startsWith(c.full_header));
  ck("contract header identity "+c.name,id(c.full_header,c.header_identity));
  ck("contract body identity "+c.name,id(c.full_declaration,c.declaration_identity));
 }
 ck("nineteen direct contracts",a.direct_defining_contracts.length===19);
 for(const p of x.authority.providers){
  const r=x.cache.restored_rows.find(r=>r.module===p.module);
  ck("actual provider source "+p.module,!!r&&id(texts.get(p.module),r.source)&&p.source.git_blob===r.source.git_blob);
  ck("actual provider object "+p.module,!!r&&eq(p.object,r.object));
 }
 ck("sixteen actual providers",x.authority.providers.length===16);
 ck("parent exact current Guard17 row",x.authority.pending_parent.source.git_blob===x.guard17.source_peers[3].source.git_blob);
 ck("own source outside current Guard17",!x.guard17.source_peers.some(z=>z.source.git_blob===a.subject.source.git_blob));
 ck("SDK toList_none actual theorem",x.optionLemmas.includes("@[simp] theorem toList_none (α : Type _) : (none : Option α).toList = [] := rfl"));
 ck("SDK toList_some actual theorem",x.optionLemmas.includes("@[simp] theorem toList_some (a : α) : (a : Option α).toList = [a] := rfl"));
 const publicText=a.public_types.map(z=>z.full_type).join("\n");
 ck("literal path premise retained",publicText.includes("(hpath : checkForwardChain (tenthWord n)\n      (tail ++ [seventhWord m]) = true)"));
 ck("positive return reserve exact",a.public_types.find(z=>z.name==="positive_return_reserve").result_type==="n + 2 ≤ m");
 ck("zero return reserve exact",a.public_types.find(z=>z.name==="zero_return_reserve").result_type==="1 ≤ m");
 ck("width balance exact",a.public_types.find(z=>z.name==="positive_return_width_balance").result_type.includes("2 * (m - (n + 2)) + 1"));
 ck("unchanged original three-edge join",s.includes("rw [three_edge_positive] at hpath"));
 ck("existing Closed path theorem reused",s.includes("forwardChain_accepted M hc (tenthWord n)"));
 ck("same original accepted source",s.includes("(ha : M.accepts (seventhWord (n + 1)))"));
 ck("same original accepted target",a.public_types.find(z=>z.name==="accepted_return_reserve").result_type==="M.accepts (seventhWord m) ∧ n + 2 ≤ m");
 ck("no return existence or target maximality",!/\b(?:Profile|MaximalProfile)\b|∃/.test(publicText));
 for(const e of x.entries){const r=x.readbacks.find(z=>z.path===e.path);ck("author full readback "+e.path,!!r&&r.git_blob===e.sha&&r.bytes===e.bytes&&r.sha256===e.sha256);}
 ck("eighteen author artifact readbacks",x.entries.length===18&&x.readbacks.length===18);
 return{schema:"P196_NINE_RETURN_OBSTRUCTION_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,scope:"Static source, type, exact inverse and dependency review; no source, certificate, trajectory, provider or native execution."};
}