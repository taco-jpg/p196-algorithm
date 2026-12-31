function checkAcceptedReuse(packet,registry,currentApi,textPin,equal){
 const checks=[];const check=(name,ok)=>checks.push({name,ok:!!ok});
 const used=[...new Set(packet.contracts.map(d=>d.module))];
 for(const module of used){const s=packet.whole_sources.find(x=>x.module===module),r=registry.find(x=>x.module===module);check(module+".source_exact_registry",!!s&&!!r&&equal(s.source,r.source));check(module+".whole_hash",!!s&&equal(textPin(s.full_source),s.source));}
 for(const d of packet.contracts){const s=packet.whole_sources.find(x=>x.module===d.module);check(d.qualified_name+".exists",!!s);check(d.qualified_name+".whole_in_source",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);check(d.qualified_name+".header_exact",d.full_declaration.startsWith(d.full_type));}
 for(const n of packet.current_caller.not_yet_retained_as_exported_contracts)check(n+".not_retained",!currentApi.retained_defining_contracts.some(d=>d.module==="P196.W20ScalarT240."+n));
 return {count:checks.length,findings:checks.filter(c=>!c.ok),checks};
}
