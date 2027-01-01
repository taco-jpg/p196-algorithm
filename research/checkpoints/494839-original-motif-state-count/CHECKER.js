function verifyStateCountPacket(I,H){
 const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});const ck=(name,v)=>checks.push({name,pass:!!v});
 eq("source whole pin",H.textPin(I.source),I.source_pin);eq("driver whole pin",H.textPin(I.driver),I.driver_pin);
 eq("source exact import",[...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalMotif196PeriodBound"]);
 eq("driver exact import",[...I.driver.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalMotifStateCount"]);
 ck("source has no unproved or native evaluation escape",!(/\b(?:sorry|admit|axiom|native_decide)\b/.test(I.source)));
 eq("six complete public declarations",I.declarations.length,6);eq("six complete imported types",I.types.length,6);
 const audits=[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("source ordered audits",audits,I.types.map(x=>x.qualified_name));
 eq("driver ordered audits",[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audits);
 for(const d of I.declarations){eq("declaration slice "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);eq("declaration header "+d.name,H.textPin(d.full_header),d.header_identity);eq("declaration body "+d.name,H.textPin(d.full_declaration),d.declaration_identity);ck("declaration public "+d.name,!d.private);}
 for(const t of I.types){eq("complete driver slice "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);eq("complete example identity "+t.name,H.textPin(t.full_imported_example),t.example_identity);eq("same quantified source/imported type "+t.name,t.complete_source_type,t.complete_imported_type);ck("direct exact theorem constant "+t.name,t.full_imported_example.endsWith("@"+t.qualified_name));}
 const table=I.providers.providers;const nodes=new Map(I.closure.nodes.map(n=>[n.module,n]));
 eq("closure unique modules",nodes.size,I.closure.nodes.length);eq("closure current authority",I.closure.current_authority.actual121,I.providers_pin);
 for(const n of I.closure.nodes){eq("whole project owner "+n.module,H.textPin(n.full_source_utf8),n.source);eq("literal imports "+n.module,[...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),n.imports);if(n.status==="QUALIFIED_CURRENT121_EXACT_SOURCE_AND_OBJECT"){const p=table.find(p=>p.module===n.module);ck("qualified provider exists "+n.module,!!p);eq("qualified source "+n.module,n.source,p?.source);eq("qualified object "+n.module,n.object,p?.object);}}
 const projected=[];for(const n of I.closure.nodes)for(const imp of n.imports)if(nodes.has(imp))projected.push(n.module+" -> "+imp);
 eq("complete project edge set",projected.sort(),I.closure.edges.map(e=>e.from+" -> "+e.to).sort());
 eq("qualified parent count",I.closure.nodes.filter(n=>n.status==="QUALIFIED_CURRENT121_EXACT_SOURCE_AND_OBJECT").length,25);
 eq("pending parent exact source",nodes.get("P196.OriginalMotif196PeriodBound").source,I.phase_pin);
 const owners=new Map(I.contracts.whole_suppliers.map(o=>[o.module,o]));
 for(const o of owners.values())eq("whole contract owner "+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const c of I.contracts.contracts){const o=owners.get(c.module);eq("contract exact owner "+c.qualified_name,c.source,o.source);eq("contract complete slice "+c.qualified_name,o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq("contract complete header "+c.qualified_name,H.textPin(c.full_header),c.header_identity);eq("contract complete body "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);}
 const sdk=new Map(I.SDK.whole_sources.map(o=>[o.module,o]));
 for(const o of sdk.values())eq("whole SDK owner "+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const c of I.SDK.contracts){const o=sdk.get(c.module);eq("SDK exact owner "+c.qualified_name,c.source,o.source);eq("SDK complete slice "+c.qualified_name,o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq("SDK complete header "+c.qualified_name,H.textPin(c.full_header),c.header_identity);eq("SDK complete body "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);}
 for(const a of I.reuse.adapters){eq("adapter exact visibility extraction "+a.name,a.donor_text.replace("private theorem "+a.donor_name,"theorem "+a.name),a.target_text);ck("adapter literal source presence "+a.name,I.source.includes(a.target_text));}
 ck("accepted cardinality theorem is called directly",I.source.includes("apply fin_injective_le 8 p"));ck("explicit classical proof form",I.source.includes("apply Classical.byContradiction"));ck("unsupported tactic removed",!I.source.includes("by_contra"));
 return{schema:"P196_ORIGINAL_MOTIF_STATE_COUNT_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_API_IDENTITIES_PASS":"STATIC_FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),execution:{native:0,compiler:0,old_provider_replay:0}};
}
