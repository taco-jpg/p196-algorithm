function reviewEntrySources(subjects, providers, H) {
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 const same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const item of subjects){
   const {api,source,label}=item,pin=api.subject.source;
   add(label+":source-pin",same(H.textPin(source),pin));
   add(label+":api-source",source===api.source_text);
   add(label+":no-proof-bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(source));
   add(label+":no-fixed-candidate",!source.includes("W20")&&!source.includes("Construction"));
   add(label+":single-reviewed-import",api.imports.length===1&&api.imports[0]===item.expected_import);
   add(label+":declaration-count",api.own_declarations.length===item.declarations);
   add(label+":audit-count",api.audits.length===item.audits);
   add(label+":ordered-audits",JSON.stringify([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(api.audits.map(x=>x.declaration.split(".").at(-1))));
   for(const d of api.own_declarations){
     add(label+":declaration-span:"+d.name,source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
     add(label+":declaration-hash:"+d.name,same(H.textPin(d.full_declaration),d.declaration_identity));
     add(label+":full-type:"+d.name,d.full_declaration.startsWith(d.full_type));
   }
   for(const d of api.direct_defining_contracts){
     const p=providers[d.source.git_blob];
     add(label+":supplier-present:"+d.qualified_name,typeof p==="string");
     add(label+":supplier-pin:"+d.qualified_name,typeof p==="string"&&same(H.textPin(p),d.source));
     add(label+":contract-span:"+d.qualified_name,typeof p==="string"&&p.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
     add(label+":contract-hash:"+d.qualified_name,same(H.textPin(d.full_declaration),d.declaration_identity));
   }
 }
 return {schema:"p196-original-uniform-nearfull-root-checks-v1",checks:checks.length,findings:checks.filter(x=>!x.pass),all_checks:checks,native_calls:0};
}
