function checkSourceDelta(X,H) {
 const checks=[]; const ok=(name,value,detail)=>checks.push({name,pass:!!value,...(detail===undefined?{}:{detail})});
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=(text,p)=>{const a=H(text);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===(p.git_blob||p.git_blob_sha1);};
 const before=JSON.parse(X.baseline_scope),repair=JSON.parse(X.repair_text),wanted=[0,1,3,4];
 ok("Four declared source indexes",eq(repair.source_pins.map(x=>x.scope_index),wanted));
 ok("One measured failure and three corresponding preventive repairs",repair.measured_failure_sources===1&&repair.identical_private_declaration_copies_repaired===4&&repair.observed_failure_module===before.targets[0].module);
 ok("Unchanged source indexes retained",eq(repair.unmodified_module_indexes,[2,5,6,7,8]));
 ok("No warning, resource, native or accepted-proof change claimed",repair.warning_flags_changed===false&&repair.limits_changed===false&&repair.native_acceptance===false&&repair.old_native_reexecuted===0);
 for(const index of wanted){
  const t=before.targets[index],p=repair.source_pins.find(x=>x.scope_index===index),n=X.sources.find(x=>x.module===t.module),v=X.reviews.find(x=>x.module===t.module);
  const old=X.baseline_targets.find(x=>x.module===t.module&&x.kind==="source"),audit=X.baseline_targets.find(x=>x.module===t.module&&x.kind==="audit"),oldReview=JSON.parse(X.baseline_targets.find(x=>x.module===t.module&&x.kind==="source_review").content),review=JSON.parse(v.content),offset=p.change.offset_utf16,label=t.module.split(".").pop();
  ok(label+": prior exact source pin",pin(old.content,p.before)&&p.before.git_blob===t.source_git_blob);
  ok(label+": current source pin and actual leaf",pin(n.content,p.source)&&n.binding.entry.sha===p.source.git_blob&&n.binding.commit==="76e79ecc604e8840d96f008494f4134e441524f9"&&n.binding.path===review.source.path);
  ok(label+": exactly one underscore insertion",n.content===old.content.slice(0,offset)+"_"+old.content.slice(offset)&&p.change.inserted==="_"&&H(n.content).bytes===H(old.content).bytes+1);
  ok(label+": complete inverse source equality",n.content.slice(0,offset)+n.content.slice(offset+1)===old.content);
  ok(label+": exact private declaration frame",old.content.split(review.exact_delta.frame_before).length===2&&old.content.replace(review.exact_delta.frame_before,review.exact_delta.frame_after)===n.content&&review.exact_delta.frame_after.replace("(_ha : a ≤ 1)","(ha : a ≤ 1)")===review.exact_delta.frame_before);
  ok(label+": genuine current report pin",pin(v.content,v.pin)&&v.binding.entry.sha===v.pin.git_blob);
  ok(label+": genuine report native contract",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===n.binding.commit&&review.module===t.module&&eq(review.endpoints,t.endpoints)&&review.checks_passed>0&&review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false);
  ok(label+": genuine source binding",review.source.commit===n.binding.commit&&review.source.path===n.binding.path&&pin(n.content,review.source)&&review.source.git_blob_sha1===p.source.git_blob);
  ok(label+": original audit authority retained",review.audit_commit===t.audit_origin_commit&&review.audit.commit===t.audit_origin_commit&&review.audit.path===t.audit_origin_path&&review.audit.git_blob_sha1===t.audit_git_blob&&pin(audit.content,review.audit));
  ok(label+": public types and callers preserved",eq(review.raw_public_types,oldReview.raw_public_types)&&eq(review.raw_expanded_types,oldReview.raw_expanded_types)&&eq(review.full_public_types,oldReview.full_public_types)&&eq(review.full_expanded_types,oldReview.full_expanded_types)&&eq(review.argument_order,oldReview.argument_order)&&eq(review.explicit_argument_counts,oldReview.explicit_argument_counts));
  ok(label+": unchanged imports and literal audit type",eq(review.imports,t.imports)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(review.full_public_types,review.full_expanded_types));
  ok(label+": genuine review retains measured versus preventive partition",review.native_failure_binding.accepted_module_count===0&&eq(review.native_failure_binding.partition.failed,[before.targets[0].module])&&review.exact_delta.scope_index===index);
 }
 const report=X.report_metadata,seal=X.final_metadata;
 ok("Actual common source review parent",eq(report.parents.map(x=>x.sha),["956af3e3dab399900e9b9406bf2fd8b11c94fce2"]));
 ok("Actual source-review final is sole report child",eq(seal.parents.map(x=>x.sha),[report.sha])&&seal.sha==="4ebadf1ab862d8c0a2060c954078712c3f5c48b4");
 ok("Source-review final has exactly one receipt addition",X.final_delta.length===1&&X.final_delta[0].status==="added"&&X.final_delta[0].path.endsWith("/PUBLICATION_READBACK.json"));
 for(let i=0;i<X.lineage.length-1;i++)ok("Prior current-control ancestry edge "+i,eq(X.lineage[i].parents,[X.lineage[i+1].sha]));
 return {schema:"p196-r126-unused-binder-source-binding-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,approval:"PREPARATORY_SOURCE_BINDINGS_ONLY_CURRENT_RUNTIME_PENDING"};
}
