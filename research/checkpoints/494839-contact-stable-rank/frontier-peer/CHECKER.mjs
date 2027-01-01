export default function checkStableRank(X,H){
const checks=[];const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}:{} )});
const eq=(a,b)=>H.canonical(a)===H.canonical(b);
const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
const imports=t=>[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
const audits=t=>[...t.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
const S=X.source,D=X.driver,A=X.api,C=X.contracts,K=X.closure,G=X.graph;
check("whole source/API identity",A.whole_source_utf8===S&&pin(A.subject.source,H.textPin(S)));
check("whole driver/API identity",A.complete_public_type_driver.whole_utf8===D&&pin(A.subject.driver,H.textPin(D)));
check("standalone declarations equal API",eq(A.own_declarations,X.declarations));
check("standalone full type rows equal API",eq(A.public_types,X.types));
check("exact own declaration/type/audit counts",A.own_declarations.length===4&&A.public_types.length===3&&A.ordered_audits.length===3);
check("source top-level declarations exactly four",[...S.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]).join("|")===A.own_declarations.map(x=>x.name).join("|"));
check("one private theorem, three public",A.own_declarations.filter(d=>d.visibility==="private").length===1&&A.own_declarations.filter(d=>d.visibility==="public").length===3);
for(const d of A.own_declarations){
 const p="declaration "+d.name;
 check(p+" whole extent",S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 check(p+" header extent",S.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
 check(p+" source owner",pin(d.source,A.subject.source));
 check(p+" declaration/header identities",pin(H.textPin(d.full_declaration),d.declaration_identity)&&pin(H.textPin(d.full_header),d.header_identity));
 const pattern=new RegExp("^(?:private )?theorem\\s+"+d.name+"\\s+");
 check(p+" complete type",d.full_header.replace(pattern,"").trim()===d.full_type);
 check(p+" namespace owner",d.module===A.subject.module&&d.namespace===A.subject.namespace&&d.qualified_name===A.subject.namespace+"."+d.name);
}
for(const [i,t]of A.public_types.entries()){
 const p="public type "+t.name,d=A.own_declarations.find(d=>d.qualified_name===t.qualified_name);
 check(p+" index and own public declaration",t.index===i&&!!d&&d.visibility==="public");
 check(p+" full type/header literal",t.full_header===d.full_header&&t.full_type===d.full_type);
 check(p+" source/header extents",t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16&&t.source_header_start_utf16===d.source_header_start_utf16&&t.source_header_end_utf16===d.source_header_end_utf16);
 check(p+" source/driver identities",pin(t.source,A.subject.source)&&pin(t.driver,A.subject.driver));
 check(p+" complete driver extent",D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
 check(p+" expected full type retained",t.full_imported_example.slice("example".length,t.full_imported_example.lastIndexOf(" := by")).trim()===t.full_type);
 check(p+" exact application and argument order",t.full_imported_example.endsWith(" := by\n  exact "+t.qualified_name+" "+t.explicit_arguments.join(" ")));
 check(p+" type/example/header identities",pin(H.textPin(t.full_type),t.type_identity)&&pin(H.textPin(t.full_imported_example),t.example_identity)&&pin(H.textPin(t.full_header),t.header_identity));
 check(p+" complete driver row",A.complete_public_type_driver.examples[i]===t.full_imported_example);
}
check("source and driver audit order",eq(audits(S),A.ordered_audits)&&eq(audits(D),A.ordered_audits));
check("public order matches audit targets",eq(A.public_type_order,A.public_types.map(t=>t.qualified_name))&&eq(A.ordered_audits,A.public_type_order));
check("driver imports only current source",eq(imports(D),[A.subject.module]));
check("source exact two direct imports",eq(imports(S),["P196.CarrySwitchOriginalContactDescent","P196.CarrySwitchOriginalActualProfilePositiveRank"]));
check("source/driver complete lexical opens/options identical",S.slice(S.indexOf("open PaperThreeRun"),S.indexOf("private theorem")).trim()===D.slice(D.indexOf("open PaperThreeRun"),D.indexOf("\nexample")).trim());
check("driver has exactly three complete examples",[...D.matchAll(/^example\b/gm)].length===3);
check("autoImplicit false retained",S.includes("set_option autoImplicit false")&&D.includes("set_option autoImplicit false"));
check("source ends namespace before exact audits",S.includes("end "+A.subject.namespace+"\n\n#print axioms"));
check("all author execution claims remain zero",Object.values(A.execution).every(v=>v===0));
check("source remains outside selected32",A.status==="SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING_OUTSIDE_GUARD32"&&!G.selected.some(r=>r.source.git_blob===A.subject.source.git_blob));
check("all 31 defining contracts present",C.count===31&&C.contracts.length===31);
for(const c of C.contracts){
 const p="contract "+c.qualified_name,raw=X.suppliers[c.source.git_blob];
 check(p+" complete source identity",typeof raw==="string"&&pin(H.textPin(raw),c.source));
 check(p+" complete UTF16 defining extent",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 check(p+" header begins declaration",c.full_declaration.startsWith(c.full_header));
 check(p+" declaration/header identities",pin(H.textPin(c.full_declaration),c.declaration_identity)&&pin(H.textPin(c.full_header),c.header_identity));
 check(p+" explicit public supplier",!c.full_header.trimStart().startsWith("private ")&&c.visibility!=="private");
 const owner=K.modules.find(r=>r.module===c.module);
 check(p+" closure owner",!!owner&&pin(owner.source,c.source));
}
const rows=new Map(K.modules.map(r=>[r.module,r]));
check("closure exactly68 unique module rows",K.modules.length===68&&rows.size===68);
check("closure exact 50 qualified/17 pending/own partition",K.modules.filter(r=>r.object).length===50&&K.modules.filter(r=>r.status==="FIXED_GUARD32_SELECTED_UNCOMPILED").length===17&&K.modules.filter(r=>r.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_GUARD32").length===1);
for(const r of G.providers){
 const z=rows.get(r.module),p="provider "+r.module;
 check(p+" exact source/object",!!z&&pin(r.source,z.source)&&pin(r.object,z.object));
 check(p+" imports and original kind",eq(r.imports,z.imports)&&r.kind===z.kind);
 check(p+" no new qualification credit",z.new_theorem_or_type_credit_from_this_packet===0&&(z.new_full_public_type_credit===undefined||z.new_full_public_type_credit===0));
 check(p+" original scope qualification",z.original_qualification_scope_unchanged===true||z.qualification?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
}
for(const r of G.selected){
 const z=rows.get(r.module),b=X.bundle.rows.find(b=>b.module===r.module),p="pending prerequisite "+r.module;
 check(p+" exact source/current32 owner",!!z&&pin(r.source,z.source)&&pin(b.source,z.source));
 check(p+" exact imports",eq(r.imports,z.imports)&&eq(imports(b.full_source),z.imports));
 check(p+" no native object or credit",z.object===null&&z.status==="FIXED_GUARD32_SELECTED_UNCOMPILED"&&z.new_theorem_or_type_credit_from_this_packet===0);
 check(p+" current selection authority",pin(z.current_selection,K.current_selected32));
}
const own=rows.get(A.subject.module);
check("own closure identity/imports/uncompiled scope",!!own&&pin(own.source,A.subject.source)&&eq(own.imports,imports(S))&&own.object===null&&own.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_GUARD32");
const deriv=K.modules.flatMap(r=>r.imports.map(to=>({from:r.module,to})));
const sortEdges=es=>es.map(e=>e.from+" -> "+e.to).sort();
check("whole derived import edge multiset",eq(sortEdges(deriv),sortEdges(K.edges)));
check("topological order exactly module set",K.topological_order.length===68&&new Set(K.topological_order).size===68&&eq([...K.topological_order].sort(),[...rows.keys()].sort()));
const pos=new Map(K.topological_order.map((m,i)=>[m,i]));
check("all project edges earlier in topological order",K.edges.every(e=>rows.has(e.to)?pos.get(e.to)<pos.get(e.from):K.standard_imports.includes(e.to)));
const seen=new Set;function visit(m){if(seen.has(m)||!rows.has(m))return;seen.add(m);rows.get(m).imports.forEach(visit);}visit(A.subject.module);
check("all68 rows reachable from own source",seen.size===68);
check("only Std standard import",eq(K.standard_imports,["Std"]));
for(const p of A.whole_supplier_sources){
const z=K.modules.find(r=>r.source.git_blob===p.git_blob);
check("whole supplier closure/imports "+p.git_blob,!!z&&pin(z.source,p)&&eq(imports(X.suppliers[p.git_blob]),z.imports));
}
check("current actual31 adoption identity",pin(K.original31_adoption,A.current_authority.actual31_adoption)&&pin(K.original31_adoption,X.actual31.pin));
check("current947 exclusion identity",pin(K.current_exclusions,A.current_authority.current947)&&pin(K.current_exclusions,H.textPin(X.contextRaw)));
check("current32 selection authority",pin(K.current_selected32,A.current_authority.selected32));
const growth=rows.get("P196.CarrySwitchOriginalProfileGrowth"),ad=X.actual31.doc.source_and_type_admissions[0];
check("Growth actual31 original admission source/object",pin(growth.source,ad.source)&&pin(growth.object,ad.object));
check("Growth original type count/scope retained",growth.public_type_count===13&&growth.qualification.original_public_type_credit===13&&growth.qualification.new_public_type_credit===0&&growth.ordered_audits.length===11);
const guard=rows.get("P196.PaperAffineDynamics.Guards");
check("affine Guards retains named-audit-only identity",guard.kind==="UNCHANGED_ACCEPTED_SOURCE_FRESH_DEPENDENCY_ARTIFACT_NAMED_AUDIT_PASS"&&guard.new_full_public_type_credit===0&&guard.original_qualification_scope_unchanged===true);
check("API own counts exact",A.counts.complete_declarations===4&&A.counts.private_proofs===1&&A.counts.public_types===3&&A.counts.ordered_audits===3&&A.counts.direct_defining_contracts===31&&A.counts.modules===68&&A.counts.current_provider_rows===50&&A.counts.pending_parent_sources===17&&A.counts.own_uncompiled===1);
return {schema:"P196_CONTACT_STABLE_RANK_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
