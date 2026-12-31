function verifyRoot361Scope(I,H){
 const checks=[],rows=[];const chk=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const p=I.plan,c=I.catalogue,s=I.selected,a=I.adoption,r=I.routes;
 const sources=[...c.accepted_pairs.map((x,i)=>({path:"catalogue.accepted_pairs["+i+"]",row:x})),...c.compiled_proof_providers.map((x,i)=>({path:"catalogue.compiled_proof_providers["+i+"]",row:x})),...c.native_inline_providers.map((x,i)=>({path:"catalogue.native_inline_providers["+i+"]",row:x})),...r.providers.map((x,i)=>({path:"routes.providers["+i+"]",row:x}))];
 chk("plan_catalogue_bindings",pinEq(p.root361.provider_catalog,I.pins.catalogue)&&pinEq(p.root361.selected_source_catalog,I.pins.selected)&&pinEq(p.root361.adoption,I.pins.adoption)&&pinEq(p.root361.copy_routes,I.pins.routes));
 chk("unique_22",p.providers.length===22&&new Set(p.providers.map(x=>x.module)).size===22);
 const by=new Map(p.providers.map(x=>[x.module,x])),seen=new Set(),stack=new Set(),topological=[],edges=[];let cycle=false,missing=[];
 function walk(m){if(seen.has(m))return;if(stack.has(m)){cycle=true;return;}const x=by.get(m);if(!x){missing.push(m);return;}stack.add(m);for(const d of x.imports){if(d.startsWith("P196.")){edges.push([m,d]);walk(d);}}stack.delete(m);seen.add(m);topological.push(m);}walk(p.root_module);
 chk("exact_root_reachable_cone",seen.size===22&&!cycle&&missing.length===0,{reachable:seen.size,cycles:cycle,missing});
 chk("no_unneeded_cutoff_or_recurrent_modules",!p.providers.some(x=>/CarrySwitch(LiteralCutoff|OriginalLiteralCutoff|RecurrentCollars)$/.test(x.module)));
 const pool=[...I.cache.restored_rows,...I.currentAdoption.accepted],overlap=p.providers.filter(x=>pool.some(y=>y.module===x.module&&pinEq(y.source,x.source)&&pinEq(y.object,x.object)));
 chk("current_pool_59_unique",pool.length===59&&new Set(pool.map(x=>x.module)).size===59);
 chk("exact_one_foundation_overlap",overlap.length===1&&overlap[0].module==="P196.Foundations.LychrelDigitSums");
 chk("reuse_flags_exact",p.providers.every(x=>x.reuse_current_object===overlap.includes(x)));
 chk("counts_exact",p.counts.needed===22&&p.counts.current_exact_overlap===1&&p.counts.new_qualified_objects===21&&p.counts.new_object_bytes===8934672&&p.providers.filter(x=>!x.reuse_current_object).reduce((n,x)=>n+x.object.bytes,0)===8934672);
 const donors=new Map(c.donors.map(x=>[x.donor_id,x]));for(const x of r.providers)donors.set(x.donor_id,x.compile_artifact);
 const selectedDonors=new Set();
 for(const x of p.providers){
   const m=x.module,rec=x.original_provider_record;
   const candidates=sources.filter(y=>y.row.module===m&&pinEq(y.row.source,x.source)&&pinEq(y.row.object,x.object));
   chk(m+"/descriptor_unique",candidates.length===1);
   const original=candidates[0]?.row;const literal={...rec};delete literal.origin_group;
   chk(m+"/descriptor_literal",!!original&&H.equal(literal,original));
   chk(m+"/identity_imports",pinEq(rec.source,x.source)&&pinEq(rec.object,x.object)&&H.equal(rec.imports,x.imports));
   const receipt=I.receipts[m];
   let scope=receipt?.verification_scope??x.qualification_scope;
   let inlineNames=[],importedNames=[],namedChecks=[],authority;
   if(scope==="ORIGINAL_ACCEPTED_AUTHORITY"){
     const ar=I.acceptedAuthority.pairs.filter(y=>y.module===m);
     chk(m+"/accepted_authority_unique",ar.length===1);
     chk(m+"/accepted_source_object_hashes",ar.length===1&&ar[0].source_sha256===x.source.sha256&&ar[0].object_sha256===x.object.sha256&&H.equal(ar[0].imports,x.imports));
     chk(m+"/accepted_authority_pin",pinEq(rec.accepted_authority,I.receiptPins.ACCEPTED_AUTHORITY));
     authority=rec.accepted_authority;
   }else if(m==="P196.Foundations.LychrelDigitSums"){
     scope="ORIGINAL_NATIVE_COMPILATION_AND_126_INLINE_AXIOMS_ONLY";
     chk(m+"/receipt_pin",pinEq(I.receiptPins[m],rec.receipt));
     chk(m+"/source_object",pinEq(receipt.source,x.source)&&pinEq(receipt.original.candidate_object,x.object));
     chk(m+"/native_pass",receipt.status==="PASS"&&receipt.original.status==="PASS"&&receipt.original.exit_code===0&&receipt.original.adoptable_object===true&&receipt.usable_fresh_object===true);
     chk(m+"/only_inline126",receipt.original.printed_axioms.length===126&&rec.exact_ordered_audit_names.length===126);
     chk(m+"/no_imported_checker_registry_promotion",rec.independent_imported_audit===false&&rec.separate_official_checker===false&&rec.canonical_registry_acceptance_claim===false);
     const old=pool.find(y=>y.module===m);
     chk(m+"/same_current_receipt",pinEq(old.member_pins.qualified_receipt,rec.receipt)&&pinEq(old.object,x.object)&&pinEq(old.source,x.source));
     inlineNames=rec.exact_ordered_audit_names;authority=rec.receipt;
   }else{
     chk(m+"/receipt_pin",pinEq(I.receiptPins[m],rec.receipt));
     chk(m+"/receipt_source_object",pinEq(receipt.source,x.source)&&pinEq(receipt.object,x.object)&&pinEq(receipt.source_after,x.source));
     chk(m+"/receipt_imports",H.equal(receipt.imports,x.imports));
     chk(m+"/original_full_pass",receipt.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&receipt.verification_status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
     chk(m+"/three_original_gates",["compile","official_checker","imported_axiom_audit"].every(k=>receipt.stages[k]?.exit_code===0&&receipt.stages[k]?.wall_timeout===false));
     chk(m+"/same_original_object",receipt.object_versions.length>=1&&receipt.object_versions.every(v=>pinEq(v.identity,x.object))&&receipt.compile_preserved_before_checker===true);
     inlineNames=receipt.inline_axiom_audit.reports.map(y=>y.name);importedNames=receipt.imported_axiom_audit.reports.map(y=>y.name);namedChecks=receipt.imported_api_type_checks?.names??[];
     chk(m+"/inline_names",receipt.inline_axiom_audit.passed===true&&H.equal(inlineNames,rec.exact_ordered_audit_names)&&H.equal(receipt.inline_axiom_audit.expected,inlineNames));
     chk(m+"/imported_names",receipt.imported_axiom_audit.passed===true&&H.equal(importedNames,rec.exact_ordered_imported_audit_names??rec.exact_ordered_audit_names)&&H.equal(receipt.imported_axiom_audit.expected,importedNames));
     chk(m+"/recorded_reports",H.equal(receipt.inline_axiom_audit.reports,rec.recorded_audit_reports)&&(!rec.recorded_imported_audit_reports||H.equal(receipt.imported_axiom_audit.reports,rec.recorded_imported_audit_reports)));
     const emittedChecks=[...receipt.imported_audit_source_utf8.matchAll(/^#check @([^\n]+)$/gm)].map(z=>z[1]);
     chk(m+"/exact_named_checks_only",H.equal(namedChecks,emittedChecks)&&H.equal(namedChecks,rec.imported_type_check_names??[])&&!/^\s*example\b/m.test(receipt.imported_audit_source_utf8));
     chk(m+"/scope_partition",scope==="PUBLIC_THEOREM_AUDITS"?namedChecks.length===0:scope==="EXISTING_CANONICAL_SOURCE_VALIDATION"&&inlineNames.length===0&&namedChecks.length===importedNames.length);
     authority=rec.receipt;
   }
   if(!x.reuse_current_object){selectedDonors.add(rec.donor_id);chk(m+"/exact_archive_route",donors.has(rec.donor_id)&&!!(rec.object_member||rec.object_member_suffix)&&!!(rec.source_member||rec.source_member_suffix));}
   rows.push({module:m,source:x.source,object:x.object,imports:x.imports,reuse_current_object:x.reuse_current_object,descriptor_path:candidates[0]?.path,descriptor_document:candidates[0]?.path.startsWith("routes")?I.pins.routes:I.pins.catalogue,original_scope:scope,authority,inline_audit_names:inlineNames,imported_axiom_names:importedNames,named_check_commands:namedChecks,complete_literal_public_type_examples_claimed:0,scope_preserved:true});
 }
 chk("three_canonical_named_check_counts",["P196.SaturatedProfile.TemplateStep","P196.RunLengthDynamics.ThreeRun.Normalize","P196.RunLengthDynamics.ThreeRun.Count"].map(m=>rows.find(x=>x.module===m).named_check_commands.length).join(",")==="9,1,7");
 chk("fifteen_public_theorem_scope_rows",rows.filter(x=>x.original_scope==="PUBLIC_THEOREM_AUDITS").length===15);
 chk("original_catalogue_17_plus_2_fresh_donors",selectedDonors.size===19&&p.original_archive_donors.length===17&&[...selectedDonors].filter(d=>!p.original_archive_donors.some(x=>x.donor_id===d)).length===2);
 const fresh=p.providers.filter(x=>sources.find(y=>y.row.module===x.module&&pinEq(y.row.source,x.source)&&y.path.startsWith("routes")));
 chk("only_two_new_adopted_rows_needed",fresh.length===2);
 for(const x of fresh){
   const ar=a.results.find(y=>y.module===x.module),sr=s.sources.find(y=>y.module===x.module),rr=r.providers.find(y=>y.module===x.module);
   chk(x.module+"/four_way_adoption_join",!!ar&&!!sr&&!!rr&&pinEq(ar.source,x.source)&&pinEq(ar.object,x.object)&&pinEq(ar.receipt,rr.receipt)&&pinEq(sr.source_identity,x.source));
   chk(x.module+"/adopted_named_audits",H.equal(ar.exact_ordered_audits.map(y=>y.name),rr.exact_ordered_audit_names)&&H.equal(sr.exact_ordered_audit_names,rr.exact_ordered_audit_names)&&sr.imported_type_check_names.length===0);
 }
 chk("no_new_execution_claim",Object.values(p.execution).every(x=>x===0)&&r.archive_downloads_by_collector===0&&r.provider_replays===0&&c.copy_only===true);
 return {schema:"P196_ROOT494839_ROOT361_ACCEPTANCE_SCOPE_CHECKS_V1",scope:"STATIC_ACCEPTANCE_AND_ORIGINAL_AUDIT_SCOPE_JOIN_ONLY",input_pins:I.pins,checks,counts:{comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,providers:22,overlap:1,additional:21,additional_bytes:8934672,archive_donors:selectedDonors.size,complete_literal_public_type_examples_claimed:0},failures:checks.filter(x=>!x.pass),resolved_rows:rows,topological_order:topological,project_edges:edges,execution:{source:0,provider:0,compiler:0,checker:0,archive_acquisition:0,endpoint_acquisition:0,ref_mutation:0}};
}