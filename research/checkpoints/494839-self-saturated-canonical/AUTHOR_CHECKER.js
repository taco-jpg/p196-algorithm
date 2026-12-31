function checkSelfSaturated(input,H){
 const checks=[],check=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const s=input.subject,mods=input.modules,by=new Map(mods.map(m=>[m.module,m]));
 check("source_pin",eq(H.textPin(s.source_text),s.source));
 check("six_declarations",s.declarations.length===6);
 check("five_audits",s.audits.length===5);
 check("source_audit_order",JSON.stringify([...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>s.module+"."+m[1]))===JSON.stringify(s.audits));
 check("no_proof_placeholder",!(/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.source_text)));
 check("driver_pin",eq(H.textPin(s.public_type_audit.source_text),s.public_type_audit.source));
 check("driver_examples",([...s.public_type_audit.source_text.matchAll(/^example\b/gm)]).length===6);
 check("driver_audit_order",JSON.stringify([...s.public_type_audit.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(s.audits));
 for(const d of s.declarations){
  check("own_header:"+d.name,s.source_text.startsWith(d.full_header,d.source_start_utf16));
  check("own_body:"+d.name,s.source_text.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  check("own_identities:"+d.name,eq(H.textPin(d.full_header),d.header_identity)&&eq(H.textPin(d.full_declaration),d.declaration_identity));
  check("driver_full_type:"+d.name,s.public_type_audit.source_text.includes(d.full_header.replace(/^(def|theorem) [^\s]+/,"example")+" :="));
 }
 check("let_header_complete",s.declarations.find(d=>d.name==="saturated_canonical_history").full_header.includes("let z :=")&&s.declarations.find(d=>d.name==="saturated_canonical_history").full_header.endsWith("v = stepWord (stepWord z)"));
 for(const m of mods){
  check("module_hash:"+m.module,eq(H.textPin(m.source_text),m.source));
  const imports=[...m.source_text.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  check("module_imports:"+m.module,JSON.stringify(imports)===JSON.stringify(m.imports));
  for(const p of m.imports)if(p!=="Std")check("edge:"+m.module+"->"+p,by.has(p));
 }
 for(const c of input.contracts){
  const m=by.get(c.module);
  check("contract_header:"+c.qualified_name,m.source_text.startsWith(c.full_header,c.source_start_utf16));
  check("contract_body:"+c.qualified_name,m.source_text.slice(c.source_start_utf16,c.source_start_utf16+c.full_declaration.length)===c.full_declaration);
  check("contract_identity:"+c.qualified_name,eq(c.source,m.source)&&eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));
 }
 const gray=new Set(),black=new Set();
 function visit(m){if(gray.has(m))throw Error("cycle "+m);if(black.has(m))return;gray.add(m);for(const p of by.get(m).imports)if(p!=="Std")visit(p);gray.delete(m);black.add(m);}
 visit(s.module);check("whole_reachable_closure",black.size===36&&mods.length===36);
 const actual=new Map(input.actual_rows.map(r=>[r.module,r]));
 check("actual_provider_count",input.providers.length===32);
 for(const p of input.providers){const a=actual.get(p.module);check("actual_provider:"+p.module,!!a&&eq(p.source,a.source)&&eq(p.object,a.object));}
 check("pending_three",input.pending.length===3&&input.pending.every(p=>!actual.has(p.module)&&by.get(p.module).status==="SELECTED_GUARD13_UNCOMPILED_PARENT"));
 check("same_C_own_provenance",s.declarations.find(d=>d.name==="original_self_saturated_invariant").full_header.includes("OddEntryProvenance C v m w"));
 check("separate_P_H2_C",s.declarations.find(d=>d.name==="original_self_saturated_two_step").full_header.includes("P.accepts v ↔ H2 C v"));
 check("P_subset_C",s.declarations.find(d=>d.name==="original_self_saturated_two_step").full_header.includes("P.accepts v → C.accepts v"));
 return {checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass)};
}