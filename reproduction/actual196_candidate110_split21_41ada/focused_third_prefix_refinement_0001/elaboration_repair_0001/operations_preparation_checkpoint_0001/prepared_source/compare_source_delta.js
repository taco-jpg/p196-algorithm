function compareFocusedTwoSiteRepair(input,H,record){
 const checks=[];
 function eq(id,actual,expected){const ok=JSON.stringify(actual)===JSON.stringify(expected);const row={id,status:ok?"PASS":"FAIL",actual,expected};checks.push(row);record(row);return ok;}
 const old=input.old.raw,neu=input.current.raw,ed=input.edits;
 const pin=H.pinText(neu);
 eq("source.original_pin",H.pinText(old),input.old.pin);
 eq("source.current_pin",pin,input.current.pin);
 eq("delta.operation_count",ed.length,2);
 let forward=old;
 for(const e of ed){
   eq("delta."+e.site+".unique_before",forward.split(e.before).length-1,1);
   eq("delta."+e.site+".source_line",old.slice(0,old.indexOf(e.before)).split("\n").length,e.original_line);
   forward=forward.replace(e.before,e.after);
 }
 eq("delta.forward_whole_bytes",forward===neu,true);
 let inverse=neu;
 for(const e of [...ed].reverse()){
   eq("delta."+e.site+".unique_after",inverse.split(e.after).length-1,1);
   inverse=inverse.replace(e.after,e.before);
 }
 eq("delta.inverse_whole_bytes",inverse===old,true);
 const imports=x=>x.split("\n").filter(l=>l.startsWith("import "));
 eq("scope.imports",imports(neu),imports(old));
 eq("scope.direct_import",imports(neu),["import P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001"]);
 const decls=x=>{
   const re=/^(?:(private)\s+)?(def|theorem|structure)\s+([A-Za-z0-9_]+)/gm;
   const rows=[...x.matchAll(re)];
   return rows.map((m,i)=>{
     const end=i+1<rows.length?rows[i+1].index:x.indexOf("\n#print axioms",m.index);
     const span=x.slice(m.index,end<0?x.length:end);
     const proof=span.indexOf(":=");
     const where=span.indexOf(" where");
     const at=proof>=0?proof:(where>=0?where:span.length);
     return {kind:m[2],name:m[3],private:!!m[1],header:span.slice(0,at).trimEnd(),span};
   });
 };
 const O=decls(old),N=decls(neu);
 eq("scope.declaration_names",N.map(x=>x.name),O.map(x=>x.name));
 eq("scope.declaration_count",N.length,O.length);
 for(let i=0;i<O.length;i++){
   eq("declaration."+O[i].name+".header",N[i]?.header,O[i].header);
   if(O[i].kind!=="theorem"||!ed.some(e=>e.site===O[i].name))eq("declaration."+O[i].name+".unchanged_span",N[i]?.span,O[i].span);
 }
 const prints=x=>x.split("\n").filter(l=>l.startsWith("#print axioms "));
 eq("scope.ordered_axiom_prints",prints(neu),prints(old));
 eq("scope.endpoint_order",prints(neu).map(x=>x.slice(14)),input.original_API.public_endpoints);
 for(const row of input.original_API.public_statement_evidence){
   eq("public_statement."+row.name,N.find(x=>x.name===row.name)?.header,row.type);
 }
 eq("scope.namespace",neu.match(/^namespace (.+)$/m)?.[1],input.original_API.namespace);
 eq("scope.options",neu.split("\n").filter(l=>l.startsWith("set_option ")),old.split("\n").filter(l=>l.startsWith("set_option ")));
 eq("pattern.start_projection",neu.includes("have hstart : projectFocusedState (withFocusedThird M).start = M.start := by\n    apply Fin.ext\n    change 0 / 385 = 0\n    exact Nat.zero_div 385\n  rw [hstart]"),true);
 eq("pattern.equality_transitivity",neu.includes("exact (run_prefix_view M xs).symm.trans (hp.trans (run_prefix_view M ys))"),true);
 const prefixText=input.pattern_source.raw;
 eq("pattern.accepted_source_start",prefixText.includes("have hstart : projectState (withTwoPairs M).start = M.start := by\n    apply Fin.ext\n    change 0 / 381 = 0\n    exact Nat.zero_div 381\n  rw [hstart]"),true);
 eq("pattern.accepted_source_transitivity",prefixText.includes(ed[1].after),true);
 eq("dependency.base_modules",input.inventory.modules.length,13);
 eq("dependency.pending_direct_module",imports(neu)[0].slice(7),input.pattern_Root_API.canonical_module);
 eq("dependency.pending_source",input.pattern_source.pin,input.pattern_Root_API.source);
 eq("dependency.no_published_object",input.pattern_Root_API.actual.object,null);
 eq("scope.forbidden_source_tokens",/\b(sorry|admit|axiom|native_decide)\b/.test(neu.replace(/^#print axioms .*$/gm,"").replace(/\/\*[\s\S]*?\*\//g,"").replace(/--.*$/gm,"")),false);
 return {status:checks.every(x=>x.status==="PASS")?"PASS_CURRENT_TWO_SITE_SOURCE_DELTA":"FAIL_CURRENT_TWO_SITE_SOURCE_DELTA",passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks,scope:"Text, identity and current dependency metadata only; no Lean source or old validator was evaluated.",declarations:N.length,definitions:N.filter(x=>x.kind==="def").length,public_endpoints:input.original_API.public_endpoints.length};
}
