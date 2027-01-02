function checkPaddingCurrentInputs(T,H){
 const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const p=JSON.parse(T.providers),old=JSON.parse(T.copy_providers),prior=JSON.parse(T.safe_original),u=JSON.parse(T.union),m=JSON.parse(T.manifest),cat=JSON.parse(T.catalog),spec=JSON.parse(T.specs),drv=JSON.parse(T.drivers);
 const a=[...p.accepted_pairs,...p.compiled_proof_providers],b=[...old.accepted_pairs,...old.compiled_proof_providers],c=[...prior.accepted_pairs,...prior.compiled_proof_providers];
 ok(a.length===16&&p.accepted_pairs.length===10&&p.compiled_proof_providers.length===6&&p.count===16,"exact current16 count");
 for(const [i,r]of a.entries())ok(eq(r,b.find(x=>x.module===r.module))&&eq(r,u.providers.find(x=>x.module===r.module)),"complete accepted row "+i);
 ok(c.length===23&&prior.accepted_pairs.length===12&&prior.compiled_proof_providers.length===11,"original23 exact shape");
 for(const [i,r]of a.slice(0,15).entries())ok(eq(r,c.find(x=>x.module===r.module)),"actual Safe original subset "+i);
 ok(!c.some(x=>x.module===a[15].module)&&a[15].module==="P196.OriginalCountObserver.HistoryTenBadSafeAncestry","Safe sole added copy");
 const available=new Set(),edges=[];for(const r of a){ok(!available.has(r.module)&&r.imports.every(x=>x==="Std"||available.has(x)),"import closure "+r.module);for(const x of r.imports)if(x.startsWith("P196."))edges.push({module:r.module,dependency:x});available.add(r.module);}
 ok(eq(edges,p.project_edges)&&p.canonical_project_edges.length===11&&eq(p.topological_order,a.map(x=>x.module)),"complete minimal graph");
 ok(eq(p.authorities,old.authorities)&&eq(p.runtime,old.runtime)&&eq(p.canonical_provider_records,old.canonical_provider_records)&&eq(p.original_first_eight_qualified_receipts,old.original_first_eight_qualified_receipts),"literal original qualification");
 ok(cat.sources.length===2&&spec.length===2&&eq(cat.selected_target_dependencies,[])&&eq(cat.audit_vector,[5,5])&&eq(cat.imported_full_type_vector,[5,5]),"two independent5/5 subjects");
 for(let i=0;i<2;i++){const t=cat.sources[i],s=spec[i],d=drv[t.module],source=t.full_source_utf8;
 ok(eq(H(source),t.source_identity)&&eq(t.source_identity,s.source)&&t.module===s.module&&t.entry_kind==="FRESH_ORIGINAL"&&t.original_catalog_sequence===null&&t.native_entries_at_preparation===0&&t.full_topological_sequence===i+1,"fresh source contract "+i);
 const directives=[...source.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
 ok(eq(directives,t.literal_audit_directives)&&directives.length===5&&directives.every(x=>!x.endsWith("\n"))&&eq(directives.map(x=>t.module+"."+x.replace(/^#print\s+axioms\s+/,"")),s.audits),"short grouped inline directives "+i);
 ok(eq(t.audit_bindings,d.bindings)&&t.imported_audit_source_utf8===d.text&&eq(t.imported_audit_source_identity,d.identity)&&eq(H(d.text),d.identity)&&eq(t.exact_ordered_imported_audit_names,s.imported_audits)&&t.expected_imported_audit_count===5,"literal imported builder "+i);
 const reports=[...d.text.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 ok(eq(reports,s.imported_audits)&&reports.every(x=>x.startsWith(t.module+"Audit."))&&t.audit_bindings.every((x,j)=>x.qualified_name===reports[j]&&x.user_qualified_name===reports[j]&&x.source_directive===directives[j]),"full Audit namespace join "+i);
 ok(t.imported_type_bindings.length===5&&eq(t.imported_type_bindings,s.imported_type_bindings)&&eq(t.imported_type_check_names,[])&&eq(t.literal_diagnostic_directives,[])&&eq(t.ordered_diagnostic_names,[]),"five full types and zero diagnostics "+i);
 ok(t.imports.length===1&&t.imports[0]===a[15].module&&eq(t.imports,s.imports)&&!m.excluded_prior_source_ids.includes(t.source_identity.git_blob),"accepted Safe dependency and exclusion "+i);
 }
 ok(m.owner_anchor===8302706624&&eq(m.controller_identity,H(T.controller))&&eq(m.provider_catalog,H(T.providers))&&eq(m.source_catalog,H(T.catalog)),"exact current manifest bindings");
 ok(T.controller.includes('if len(ids) > 2 or len(ids) != len(set(ids))')&&T.controller.includes('len(INITIAL_PROVIDER_MODULES) != 16'),"actual Python cardinalities");
 return{schema:"P196_PADDING_TWO_CURRENT16_ACTUAL_INPUT_CHECKS_V1",status:"PASS_STATIC",check_count:checks.length,checks,Python_executed:false,native_processes:0,source_claims:0,source_mathematics_rechecked:false};
}
