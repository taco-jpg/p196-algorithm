function(inputs,H) {
 const c=inputs.original,o=inputs.overlay,sd=inputs.sourceDelta,ad=inputs.auditDelta;
 const all=inputs.all.targets,standalone=inputs.standalone.targets,basis=inputs.basis,rows=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a&&b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const check=(id,ok)=>rows.push({id,pass:!!ok});
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imports=raw=>[...raw.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1].trim());
 function fullType(header) {
  let s=header.replace(/^(?:private )?(?:theorem|def|inductive|structure)\s+\S+\s*/,""),depth=0,pos=-1;
  for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;if(")]}".includes(s[i]))depth--;if(s[i]===":"&&depth===0){pos=i;break;}}
  if(pos<0)throw Error("Missing result colon");
  const b=s.slice(0,pos).trim(),r=s.slice(pos+1).trim();return b?"∀ "+b+",\n  "+r:r;
 }
 function renameType(text,pairs){for(const [from,to] of pairs)text=text.replace(new RegExp("\\b"+from+"\\b","g"),to);return text;}
 check("counts/five-sources",c.sources.length===5);
 check("counts/thirty-three-declarations",c.sources.reduce((n,s)=>n+s.declarations.length,0)===33);
 check("counts/sixteen-full-defining-documents",c.complete_defining_documents.length===16);
 check("counts/sixty-three-selected-spans",c.complete_defining_documents.reduce((n,s)=>n+s.selected_interfaces.length,0)===63);
 check("counts/target-groups",all.length===5&&standalone.length===3);
 check("counts/thirteen-exports",all.reduce((n,s)=>n+s.ordered_public_endpoints.length,0)===13);
 check("delta/old-full-source-pin",pin(H(sd.old_source),sd.original_source));
 check("delta/new-full-source-pin",pin(H(sd.current_source_text),sd.current_source));
 check("delta/old-source-equals-frozen-core",sd.old_source===c.sources[1].complete_source);
 check("delta/current-overlay-source-exact",sd.current_source_text===o.complete_current_source);
 check("delta/single-import-forward",sd.old_source.replace(sd.forward.anchor,sd.forward.anchor+sd.forward.insert_after)===sd.current_source_text);
 check("delta/single-import-reverse",sd.current_source_text.replace(sd.reverse.remove_exact,"")===sd.old_source);
 check("delta/import-count-one",sd.current_source_text.split(sd.reverse.remove_exact).length===2);
 check("delta/overlay-declarations-count",o.all_six_declarations.length===6);
 for(let i=0;i<o.all_six_declarations.length;i++){
  const d=o.all_six_declarations[i],old=c.sources[1].declarations[i];
  check("delta/core-declaration/"+d.name,d.name===old.name&&d.header===old.header&&d.complete_declaration===old.complete_text&&pin(d.header_pin,old.header_pin)&&pin(d.complete_declaration_pin,old.complete_pin));
 }
 for(let i=0;i<c.sources.length;i++){
  const s=c.sources[i],t=all[i],raw=i===1?o.complete_current_source:s.complete_source,sp=i===1?o.current_source:s.source;
  check(s.module+"/source-pin",pin(H(raw),sp)&&pin(t.source,sp));
  check(s.module+"/imports",same(imports(raw),t.imports));
  check(s.module+"/complete-declaration-order",same([...raw.matchAll(/^(?:private )?(?:theorem|def|inductive|structure) ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),s.declarations.map(d=>d.name)));
  check(s.module+"/public-endpoint-order",same(t.ordered_public_endpoints,s.ordered_public_endpoints)&&same(t.ordered_audit_endpoints,s.ordered_public_endpoints)&&same(t.endpoints,s.ordered_public_endpoints));
  check(s.module+"/zero-native-current-boundary",t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.current_operation_native_entries===0&&t.expected_object===null);
  for(const d of s.declarations)check(s.module+"/declaration/"+d.name,pin(H(d.complete_text),d.complete_pin)&&pin(H(d.header),d.header_pin)&&s.complete_source.slice(d.start,d.end)===d.complete_text&&raw.includes(d.complete_text)&&d.complete_text.startsWith(d.header));
  const a=t.literal_imported_audit;
  check(s.module+"/audit-pin",pin(H(a.raw),a.pin)&&pin(a.pin,t.literal_type_audit));
  check(s.module+"/audit-controls",["set_option autoImplicit false","set_option Elab.async false","set_option pp.deepTerms true","set_option pp.maxSteps 1000000"].every(x=>a.raw.split(x).length===2));
  check(s.module+"/audit-endpoint-order",same([...a.raw.matchAll(/^#check (.+)$/gm)].map(x=>x[1]),t.ordered_public_endpoints)&&same([...a.raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.ordered_public_endpoints));
  for(const e of t.ordered_endpoint_headers){
   const name=e.name.slice(s.namespace.length+1),d=s.declarations.find(x=>x.name===name);
   check(s.module+"/export/"+name+"/exact-header",!!d&&d.header===e.header&&pin(d.header_pin,e.header_pin)&&pin(d.complete_pin,e.complete_declaration_pin));
   check(s.module+"/export/"+name+"/literal-type",!!d&&norm(renameType(fullType(d.header),e.proof_binder_alpha_renames||[]))===norm(e.literal_audit_type));
   check(s.module+"/export/"+name+"/literal-assertion",a.raw.includes("example : "+e.literal_audit_type+" :=\n  "+e.name));
  }
  if(i<3)check(s.module+"/standalone-projection",same(t,standalone[i]));
 }
 for(const d of c.complete_defining_documents){
  check("provider/"+d.module+"/whole-text-pin",pin(H(d.complete_source),d.source));
  check("provider/"+d.module+"/literal-imports",same(imports(d.complete_source),d.imports));
  for(const s of d.selected_interfaces){
   check("provider/"+d.module+"/"+s.name+"/full-span",d.complete_source.slice(s.start,s.end_exclusive)===s.complete_declaration&&pin(H(s.complete_declaration),s.complete_declaration_pin));
   check("provider/"+d.module+"/"+s.name+"/header",s.complete_declaration.startsWith(s.header)&&pin(H(s.header),s.header_pin));
  }
  if(d.accepted_binding){
   const b=basis.find(x=>x.module===d.module);
   check("provider/"+d.module+"/accepted-source-object-binding",!!b&&pin(b.source,d.accepted_binding.source)&&pin(b.object,d.accepted_binding.object)&&pin(b.source,d.source)&&same(b.imports,d.accepted_binding.imports));
  }
 }
 for(const s of c.sources.filter(x=>x.helper_attribution)){
  const a=s.helper_attribution,doc=c.complete_defining_documents.find(x=>pin(x.source,a.source));
  for(const name of a.names)check("attribution/"+s.module+"/"+name,s.declarations.find(x=>x.name===name).complete_text===doc.selected_interfaces.find(x=>x.name===name).complete_declaration&&a.novelty===0);
 }
 for(const a of ad.items){
  const t=all.find(x=>x.module===a.module),old=c.sources.find(x=>x.module===a.module);
  check("audit-delta/"+a.module+"/old-current-pins",pin(H(a.complete_old_literal),a.old_pin)&&pin(H(a.complete_current_literal),a.current_pin));
  check("audit-delta/"+a.module+"/forward",a.complete_old_literal.replace("set_option autoImplicit false\n","set_option autoImplicit false\n"+ad.added_directives)===a.complete_current_literal);
  check("audit-delta/"+a.module+"/reverse",a.complete_current_literal.replace(ad.added_directives,"")===a.complete_old_literal);
  check("audit-delta/"+a.module+"/original-current-binding",a.complete_old_literal===old.literal_audit.raw&&a.complete_current_literal===t.literal_imported_audit.raw);
 }
 const available=new Map(c.standalone_closure.accepted.map(x=>[x.module,x]));
 for(const p of c.standalone_closure.accepted){
  const b=basis.find(x=>x.module===p.module);
  check("standalone/"+p.module+"/exact-accepted-row",!!b&&pin(b.source,p.source)&&pin(b.object,p.object)&&same(b.imports,p.imports));
 }
 for(const t of standalone){
  for(const im of t.imports.filter(x=>x!=="Std")){
   const b=t.current_import_bindings.find(x=>x.module===im),actual=available.get(im);
   check("standalone/"+t.key+"/import/"+im,!!b&&!!actual&&pin(b.source,actual.source)&&((b.object===null&&actual.object===null)||pin(b.object,actual.object)));
  }
  available.set(t.module,{source:t.source,object:null,imports:t.imports});
 }
 check("source-boundary/first-hit-only",all[4].ordered_endpoint_headers.at(-1).header===c.sources[4].declarations.at(-1).header&&c.sources[4].declarations.at(-1).header.includes("(hseg : FirstHitSegment t W L g d)"));
 check("source-boundary/pending-original-history",all.slice(3).every(t=>t.native_scope==="ORIGINAL_HISTORY_PENDING_IMPORTS_RETAINED"&&t.current_import_bindings.some(x=>x.kind==="UNCHANGED_ORIGINAL_HISTORY_PENDING_NATIVE"&&x.object===null)));
 return {schema:"p196.orbit.hnine.current-peer-data.v1",scope:"NEW_CURRENT_SOURCE_AND_SELECTED_API_BINDINGS_ONLY",checks:rows,pass_count:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass),repeated_author_checks:0,inverse_calls:0,native_calls:0};
}