function run(I,H) {
 const checks=[],findings=[];
 const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,ok});if(!ok)findings.push({label,actual:a,expected:b});};
 const pin=(label,raw,p)=>eq(label,H.textPin(raw),p);
 for(const [tag,w] of Object.entries(I.documents)) pin("document."+tag,w.raw,w.pin);
 const src=I.documents.SOURCE.raw,drv=I.documents.DRIVER.raw;
 const d=JSON.parse(I.documents.DECLARATIONS.raw),t=JSON.parse(I.documents.TYPES.raw);
 const c=JSON.parse(I.documents.CONTRACTS.raw),s=JSON.parse(I.documents.SDK.raw);
 const cl=JSON.parse(I.documents.CLOSURE.raw),q=JSON.parse(I.documents.QUALIFICATION.raw),r=JSON.parse(I.documents.REUSE.raw);
 const authority=JSON.parse(I.authority.raw);
 const audits=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source.audits",audits(src),t.ordered_axiom_audits);
 eq("driver.audits",audits(drv),t.ordered_axiom_audits);
 eq("source.imports",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.OriginalMotifNineRightDefect"]);
 eq("driver.imports",[...drv.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.OriginalMotifNineRightCore"]);
 eq("source.no_proof_holes",/\b(?:sorry|admit|unsafe|native_decide)\b/.test(src),false);
 eq("declaration.count",d.declarations.length,16);
 eq("private.count",d.declarations.filter(x=>x.private).length,10);
 eq("types.count",t.types.length,6);
 const extent=(label,row,raw)=>{
   eq(label+".literal",raw.slice(row.source_start_utf16,row.source_end_utf16),row.full_declaration);
   eq(label+".start_byte",H.textPin(raw.slice(0,row.source_start_utf16)).bytes,row.source_start_byte);
   eq(label+".end_byte",H.textPin(raw.slice(0,row.source_end_utf16)).bytes,row.source_end_byte);
   pin(label+".header_hash",row.full_header,row.header_identity);
   pin(label+".decl_hash",row.full_declaration,row.declaration_identity);
   eq(label+".header_prefix",row.full_declaration.startsWith(row.full_header),true);
 };
 for(const x of d.declarations){eq("own."+x.name+".source",x.source,I.documents.SOURCE.pin);extent("own."+x.name,x,src);}
 for(const x of t.types){
   const z=d.declarations.find(a=>a.name===x.name);
   eq("type."+x.name+".source_header",x.complete_source_type,z.full_header);
   pin("type."+x.name+".type_hash",x.complete_imported_type,x.type_identity);
   pin("type."+x.name+".example_hash",x.complete_imported_example,x.example_identity);
   eq("type."+x.name+".driver_extent",drv.slice(x.driver_start_utf16,x.driver_end_utf16),x.complete_imported_example);
   eq("type."+x.name+".driver_start",H.textPin(drv.slice(0,x.driver_start_utf16)).bytes,x.driver_start_byte);
   eq("type."+x.name+".driver_end",H.textPin(drv.slice(0,x.driver_end_utf16)).bytes,x.driver_end_byte);
   eq("type."+x.name+".full_forall",x.complete_imported_example,"example : "+x.complete_imported_type+" :=\n  @"+x.qualified_name);
   eq("type."+x.name+".audit",x.axiom_audit,"#print axioms "+x.qualified_name);
 }
 const qual=(label,v,module,source)=>{
   eq(label+".authority",v.authority,I.authority.pin);
   const ix=authority.providers.findIndex(a=>a.module===module);
   eq(label+".nonnegative_index",ix>=0,true);
   eq(label+".path",v.path,["providers",ix]);
   eq(label+".row",v.complete_original_scope,authority.providers[ix]);
   eq(label+".source",source,authority.providers[ix].source);
 };
 for(const n of cl.nodes){
   pin("node."+n.module+".whole",n.full_source_utf8,n.source);
   eq("node."+n.module+".imports",[...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(m=>m[1]),n.imports);
   if(n.module!==cl.root)qual("node."+n.module,n.qualification,n.module,n.source);
   else{eq("own.node.source",n.source,I.documents.SOURCE.pin);eq("own.node.object",n.object,null);}
 }
 eq("closure.count",cl.nodes.length,26);
 eq("closure.qualified",cl.counts.qualified_parents,25);
 eq("closure.pending",cl.counts.pending_parents,0);
 for(const x of q.qualified_parent_rows)qual("qualification."+x.module,x,x.module,x.source);
 for(const w of c.whole_sources)pin("contract.owner."+w.module,w.full_source_utf8,w.source);
 for(const x of c.contracts){
   const w=c.whole_sources.find(a=>a.module===x.module);
   eq("contract."+x.qualified_name+".source",x.source,w.source);
   eq("contract."+x.qualified_name+".private",x.private,false);
   extent("contract."+x.qualified_name,x,w.full_source_utf8);
   qual("contract."+x.qualified_name,x.current_qualification,x.module,x.source);
 }
 for(const w of s.whole_sources){
   pin("sdk.owner."+w.module,w.full_source_utf8,w.source);
   eq("sdk.owner."+w.module+".official",/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\/src\//.test(w.official_url),true);
 }
 for(const x of s.contracts){
   const w=s.whole_sources.find(a=>a.module===x.module);
   eq("sdk."+x.qualified_name+".source",x.source,w.source);
   extent("sdk."+x.qualified_name,x,w.full_source_utf8);
 }
 for(const x of r.rows){
   const local=d.declarations.find(a=>a.name===x.local_name),w=r.whole_donor_sources.find(a=>a.module===x.donor.module);
   eq("reuse."+x.local_name+".own",local.full_declaration,x.full_local_declaration);
   eq("reuse."+x.local_name+".literal",x.full_local_declaration,x.donor.full_declaration);
   extent("reuse."+x.local_name,x.donor,w.full_source_utf8);
   qual("reuse."+x.local_name,x.donor.current_qualification,x.donor.module,x.donor.source);
 }
 const split=r.local_split_definition;
 pin("split.definition.only.whole",split.full_source_utf8,split.source);
 eq("split.definition.only.private",split.full_local_declaration,"private "+split.full_donor_declaration);
 eq("split.definition.not_imported",cl.nodes.some(x=>x.module===split.module),false);
 const inv=JSON.parse(I.documents.DRIVER_INVERSE.raw);
 pin("driver.history.before",inv.full_before_utf8,inv.before);
 pin("driver.history.after",inv.full_after_utf8,inv.after);
 eq("driver.history.current",inv.after,I.documents.DRIVER.pin);
 eq("driver.history.six_explicit_RHS",inv.full_before_utf8.replace(/\n  P196\.OriginalMotifNineRightCore\./g,"\n  @P196.OriginalMotifNineRightCore."),inv.full_after_utf8);
 return {schema:"P196_NINE_RIGHT_CORE_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,failures:findings.length,checks,findings,scope:"Pure exact-byte, declaration/type/owner/SDK/reuse joins only. No Lean elaboration, source execution, native qualification, or mathematical proof claim."};
}
