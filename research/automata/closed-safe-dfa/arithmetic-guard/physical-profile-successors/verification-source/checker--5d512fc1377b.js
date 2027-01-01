function reviewPhysicalProfileRepair(texts,H){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(id,a,b)=>add(id,H.equal(a,b));
 const get=s=>{if(typeof texts[s]!=="string")throw Error("Missing saved text "+s);return texts[s];};
 const doc=s=>JSON.parse(get(s)),pin=s=>H.textPin(s),ident=(id,s,p)=>eq(id,pin(s),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const R={source:"592c2c6944d0d1ff72075173495c48d87c0882cb",inverse:"3657298ba54faea2964aa7e1b1000e28dd3d3af2",
 api:"4a08c55b0027a2daab70dbac89d08a200c361ee4",types:"4ad8282094d2e832edd39069306c0e19b5b3b8a8",
 driver:"845c1afe929fd0dce54a399ecdd592919901f629",stdout:"ae8f8dc07f73b6d0383b9f8852b3a60bb76cf3b0",
 receipt:"a9b4c160977d21d39ce4f9033044d65ecb72c735",adoption:"78a1bff7f68f99682905b3b75ec2bd125f593dae",
 closure:"ec2a18b62aceaafc57f07b6fba952e7c2c57292b",contracts:"3385a170aa3383d86e55ad43e2528d244da416c3",
 index:"5d9aba59d26fe1f25caa67e67ab5efcd41f4abca",map:"bd1741c346fe5d7377a0d3ee3639613203c36629",
 append:"adba028b94fbc30d09da21625be950755633fbf3",handoff:"3d96439164a1ffbbf72cc4ffba5ab07e295eba4a",
 sourcePeer:"6d9e896cb4031eb8056f09b626019fea610a910b",driverPeer:"1921073e91082edcc783cfd1c29b1e5732c86a16",
 oldTypes:"6938043c638951ec3eef6d2c0229c8cea69ba0d3",
 oldQualified:"5ca9b35da483ce717f9603d5357c3d6408efae62",parentQualified:"4a9b0ab1388454284e256ff2420ae5a82ada62e7",
 parentTypeReceipt:"131ef1c09a017f6af34c35f5fd055ba63b27be44"};
 for(const[k,s]of Object.entries(R))eq("input_git_"+k,pin(get(s)).git_blob,s);
 const source=get(R.source),driver=get(R.driver),inv=doc(R.inverse),api=doc(R.api),types=doc(R.types),
  cl=doc(R.closure),co=doc(R.contracts),ad=doc(R.adoption),ix=doc(R.index),oldTypes=doc(R.oldTypes),
  sp=doc(R.sourcePeer),dp=doc(R.driverPeer),module=api.subject.module;
 ident("current_source",source,api.subject.source);ident("current_driver",driver,api.subject.driver);
 eq("complete_source_utf8",api.full_source_utf8,source);eq("complete_driver_utf8",api.full_driver_utf8,driver);
 ident("inverse_before",inv.before_utf8,inv.before);ident("inverse_after",inv.after_utf8,inv.after);
 eq("inverse_subject",inv.after_utf8,source);eq("one_changed_region",inv.regions.length,1);
 let forward=inv.before_utf8,reverse=inv.after_utf8;
 for(const [i,r]of inv.regions.entries()){
  eq("forward_literal_"+i,forward.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);
  eq("UTF8_offset_"+i,H.utf8(forward.slice(0,r.offset_utf16)).length,r.offset_utf8);
  forward=forward.slice(0,r.offset_utf16)+r.after+forward.slice(r.offset_utf16+r.before.length);
 }
 for(const [i,r]of [...inv.regions].reverse().entries()){
  eq("reverse_literal_"+i,reverse.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);
  reverse=reverse.slice(0,r.offset_utf16)+r.before+reverse.slice(r.offset_utf16+r.after.length);
 }
 eq("whole_forward",forward,source);eq("whole_reverse",reverse,inv.before_utf8);
 eq("changed_declaration_name",inv.changed_declaration,api.subject.namespace+".block_rank");
 const decls=api.complete_declarations;
 eq("declaration_count",decls.length,25);
 const scanned=[...source.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(x=>x[1]);
 eq("whole_declaration_coverage",scanned,decls.map(x=>x.name));
 for(const [i,d]of decls.entries()){
  eq("declaration_slice_"+i,source.slice(d.start_utf16,d.end_utf16),d.exact_text);
  ident("declaration_identity_"+i,d.exact_text,d.declaration_identity);
  ident("header_identity_"+i,d.header,d.header_identity);
  add("old_header_unchanged_"+i,inv.before_utf8.includes(d.header));
  if(d.name!=="block_rank")add("entire_other_body_unchanged_"+i,inv.before_utf8.includes(d.exact_text));
 }
 const changed=decls.find(x=>x.name==="block_rank"),r=inv.regions[0];
 eq("changed_body_private",changed.private,true);
 add("region_inside_changed_declaration",changed.start_utf16<=r.offset_utf16&&r.offset_utf16+r.after.trimEnd().length<=changed.end_utf16);
 add("only_none_branch_change",r.after.startsWith("  | none =>\n"));
 add("explicit_growth_cases",r.after.includes("by_cases hg : growth=0"));
 add("zero_growth_reduction",r.after.includes("simp only [profileBlock,if_pos hg] <;> rfl"));
 add("nonzero_growth_reduction",r.after.includes("simp only [profileBlock,if_neg hg] <;> rfl"));
 const oldTarget=oldTypes.targets.find(t=>t.module===module);
 eq("historical_source_pin",oldTarget.source,inv.before);
 eq("literal_historical_driver",oldTarget.driver,api.subject.driver);
 const spr=sp.sources.find(x=>x.module===module),dpr=dp.targets.find(x=>x.module===module);
 eq("historical_source_peer_subject",spr.source,inv.before);
 eq("historical_source_peer_findings",sp.unresolved_findings,[]);
 eq("historical_driver_peer_subject",dpr.driver,api.subject.driver);
 eq("historical_driver_count",dpr.full_public_types,18);
 eq("public_type_count",api.public_types.length,18);eq("type_row_count",types.rows.length,18);
 const resolve=(d,path)=>path.reduce((x,k)=>x[k],d);
 const openings=raw=>[...raw.matchAll(/^open (.+)$/gm)].map(x=>x[1]);
 eq("lexical_opens_match",openings(driver),openings(source));
 add("noncomputable_driver",driver.includes("noncomputable section"));
 eq("driver_import",[...driver.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
 eq("driver_example_count",(driver.match(/^example\s*:/gm)||[]).length,18);
 for(const [i,t]of api.public_types.entries()){
  const old=oldTarget.types[i],row=types.rows[i],d=resolve(api,row.source_declaration_path);
  eq("full_type_unchanged_"+i,t.full_type,old.full_type);
  eq("full_header_unchanged_"+i,t.header,old.header);
  eq("type_name_unchanged_"+i,t.name,old.name);
  eq("current_type_header_slice_"+i,source.slice(t.current_source_header_utf16.start,t.current_source_header_utf16.end),t.header);
  eq("current_import_example_slice_"+i,driver.slice(t.driver_example_utf16.start,t.driver_example_utf16.end),t.full_example);
  eq("row_subject_"+i,{source:row.source,driver:row.driver,api:row.api},
    {source:api.subject.source,driver:api.subject.driver,api:pin(get(R.api))});
  eq("row_declaration_"+i,row.complete_source_declaration,d.exact_text);
  eq("row_source_header_"+i,row.complete_source_header,t.header);
  eq("row_complete_type_"+i,row.complete_source_type,t.full_type);
  eq("row_complete_example_"+i,row.complete_imported_example,t.full_example);
  ident("row_example_identity_"+i,row.complete_imported_example,row.imported_example_identity);
  eq("row_prior_type_contract_"+i,resolve(oldTypes,row.type_contract_path).full_type,t.full_type);
  eq("row_source_extent_"+i,source.slice(row.source_header_start_utf16,row.source_header_end_utf16),row.complete_source_header);
  eq("row_driver_extent_"+i,driver.slice(row.driver_example_start_utf16,row.driver_example_end_utf16),row.complete_imported_example);
 }
 const labels=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("source_four_literal_audits",labels(source),api.ordered_source_audits);
 eq("driver_four_literal_audits",labels(driver),api.ordered_driver_audits);
 eq("qualified_audit_order",api.ordered_qualified_audits,api.ordered_source_audits.map(x=>api.subject.namespace+"."+x));
 eq("legacy_qualified_audit_order",api.ordered_qualified_audits,oldTarget.expected_ordered_audits);
 eq("driver_full_qualified_audits",labels(driver),api.ordered_qualified_audits);
 eq("literal_audit_commands",api.source_audit_commands,labels(source).map(x=>"#print axioms "+x));
 eq("four_audits",labels(source).length,4);
 const ti=doc(ix.type_binding_inverse.git_blob);
 eq("type_inverse_after",ti.after,pin(get(R.types)));
 eq("type_inverse_rows_after",ti.after_rows,types.rows);
 eq("type_inverse_module_after",ti.after_module,types.module);
 eq("type_inverse_module_source_before",ti.before_module.source,inv.before);
 eq("type_inverse_module_driver_retained",ti.before_module.driver,ti.after_module.driver);
 const invariantFields=["qualified_name","complete_source_header","complete_source_type","complete_imported_example","imported_example_identity","driver","driver_example_start_utf16","driver_example_end_utf16"];
 for(let i=0;i<18;i++)for(const key of invariantFields)eq("type_addition_literal_"+i+"_"+key,ti.before_rows[i][key],ti.after_rows[i][key]);
 const providers=cl.providers,byModule=new Map(providers.map(p=>[p.module,p]));
 eq("provider_count",providers.length,21);eq("whole_module_count",cl.module_order.length,22);
 eq("unique_provider_modules",byModule.size,21);
 eq("current_own_source",cl.own.source,api.subject.source);
 eq("current_own_no_object",cl.own.object,null);
 eq("current_own_pending",cl.own.status,"SOURCE_ONLY_UNCOMPILED");
 eq("direct_import",cl.own.imports,["P196.CarrySwitchProfileFragments"]);
 eq("source_actual_imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),cl.own.imports);
 const names=new Set([...byModule.keys(),module]);
 for(const [i,p]of providers.entries()){
  ident("provider_full_source_identity_"+i,p.full_source,p.source);
  const im=[...p.full_source.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  eq("provider_imports_"+i,im,p.imports);
  add("provider_closure_imports_"+i,im.filter(x=>x.startsWith("P196.")).every(x=>names.has(x)));
  const qdoc=doc(p.qualification.document.git_blob);
  ident("provider_qualification_document_"+i,get(p.qualification.document.git_blob),p.qualification.document);
  const record=resolve(qdoc,p.qualification.path);
  eq("provider_complete_original_record_"+i,p.original_qualification_record,record);
  eq("provider_original_source_"+i,p.source,record.source);
  eq("provider_original_object_"+i,p.object,record.object);
  eq("provider_no_added_type_credit_"+i,p.new_full_type_credit,0);
 }
 const used=new Set([module]),walk=m=>{const p=m===module?cl.own:byModule.get(m);if(!p)throw Error("Missing closure module");for(const d of p.imports.filter(x=>x.startsWith("P196.")))if(!used.has(d)){used.add(d);walk(d);}};
 walk(module);
 eq("necessary_entire_closure",Array.from(used).sort(),Array.from(names).sort());
 eq("closure_order_exact_members",[...cl.module_order].sort(),Array.from(names).sort());
 const position=new Map(cl.module_order.map((x,i)=>[x,i]));
 add("topological_module_order",[...providers,cl.own].every(p=>p.imports.filter(x=>x.startsWith("P196.")).every(x=>position.get(x)<position.get(p.module))));
 eq("contract_count",co.contracts.length,77);
 for(const [i,c]of co.contracts.entries()){
  const p=byModule.get(c.owner_module);
  eq("contract_current_owner_"+i,c.owner_identity,p.source);
  eq("contract_complete_slice_"+i,p.full_source.slice(c.start_utf16,c.end_utf16),c.exact_text);
  ident("contract_identity_"+i,c.exact_text,c.declaration_identity);
 }
 eq("rank_owner_actual_source",co.contracts.find(c=>c.name==="rank").owner_identity,
    byModule.get("P196.CarrySwitchProfileFragments").source);
 eq("mark_contract",co.contracts.find(c=>c.name==="mark").exact_text,
    "def mark (o : Option Nat) : Nat := if o=none then 1 else 0");
 eq("rank_contract",co.contracts.find(c=>c.name==="rank").exact_text,
    "def rank : List MarkedRun → Nat\n  | [] => 0\n  | (_,o)::ps => mark o + rank ps");
 const rejection=ad.rejected_sources.find(x=>x.module===module),receipt=doc(R.receipt),qualified=doc(R.oldQualified);
 eq("exact_rejected_original",api.original_failure.record,rejection);
 eq("failed_receipt_source",receipt.source,inv.before);eq("failed_source_status",receipt.status,"REJECTED");
 eq("failed_source_exit",receipt.exit_code,1);eq("failed_source_no_object",receipt.adoptable_object,false);
 eq("failed_qualification_whole_original",qualified.original,receipt);
 eq("failed_qualification_status",qualified.status,"REJECTED");
 eq("failed_qualification_not_usable",qualified.usable_fresh_object,false);
 add("failed_qualification_no_type_entry",!Object.prototype.hasOwnProperty.call(qualified,"imported_type_audit"));
 eq("original_stdout_size_sha",receipt.stdout,{bytes:pin(get(R.stdout)).bytes,sha256:pin(get(R.stdout)).sha256});
 add("original_line138_diagnostic",get(R.stdout).includes(":138:16: error: tactic 'rfl' failed"));
 add("original_impossible_none_branch",get(R.stdout).includes("none = some"));
 add("original_sorry_evidence_retained",get(R.stdout).includes("sorryAx"));
 eq("api_original_stdout",api.original_failure.stdout,pin(get(R.stdout)));
 eq("api_original_adoption",api.original_failure.adoption,pin(get(R.adoption)));
 const parent=byModule.get("P196.CarrySwitchProfileFragments"),pq=doc(R.parentQualified),pt=doc(R.parentTypeReceipt);
 eq("direct_parent_actual_admission",parent.original_qualification_record,ad.source_and_type_admissions[0]);
 eq("parent_final_PASS",pq.status,"PASS");eq("parent_usable",pq.usable_fresh_object,true);
 eq("parent_source_PASS",pq.original.status,"PASS");eq("parent_type_PASS",pq.imported_type_audit.status,"PASS");
 eq("parent_original_source",pq.source,parent.source);eq("parent_original_object",pq.original.candidate_object,parent.object);
 eq("parent_exact_type_receipt",pq.imported_type_audit,pt);eq("parent_exact_type_count",pt.public_type_count,24);
 eq("parent_source_audits",pq.original.printed_axioms.map(x=>x.declaration),parent.original_qualification_record.ordered_source_audits);
 eq("parent_type_audits",pt.printed_axioms.map(x=>x.declaration),parent.original_qualification_record.ordered_type_audits);
 add("parent_allowed_axioms_only",[...pq.original.printed_axioms,...pt.printed_axioms].every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 const readiness=doc(ix.readiness.git_blob);
 eq("readiness_source",readiness.source,api.subject.source);eq("readiness_driver",readiness.driver,api.subject.driver);
 eq("readiness_exact_parent",readiness.direct_imports[0].object,parent.object);
 eq("readiness_fresh_never_invoked",readiness.statuses.fresh_source,"NEVER_INVOKED");
 eq("readiness_old_rejected",readiness.statuses.old_source,"REJECTED_AND_CONSUMED");
 const map=doc(R.map),append=doc(R.append),placements=[...map.entries,...append.entries];
 eq("author_placements",placements.length,17);eq("author_unique_paths",new Set(placements.map(x=>x.path)).size,17);
 for(const [i,x]of placements.entries()){ident("author_delivery_"+i,get(x.sha),{git_blob:x.sha,bytes:x.bytes,sha256:x.sha256});add("checkpoint_only_"+i,!x.path.startsWith("lean/")&&!x.path.endsWith("/ACTIVATE.json"));}
 for(const [key,sha]of Object.entries({source:R.source,driver:R.driver,api:R.api,full_types:R.types,closure:R.closure,defining_contracts:R.contracts,source_inverse:R.inverse,original_adoption:R.adoption}))eq("index_binding_"+key,ix[key],pin(get(sha)));
 eq("author_static_no_open_findings",doc(ix.checks.git_blob).findings,[]);
 return {schema:"P196_PHYSICAL_PROFILE_SUCCESSOR_MEASURED_REPAIR_PEER_CHECKS_V1",
 comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,
 scope:"One measured private proof body, complete unchanged public interfaces/driver/audits, exact current closure 和 saved original outcome bindings. Existing supplier proof reviews are reused.",
 execution:{source:0,driver:0,provider:0,original_endpoint:0,ref:0}};
}
