function review249Custody(U,ctx,H){
 const rows=[],add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 for(const member of ctx.index.members){
  const t=ctx.bodies[member.path];
  add("complete author input "+member.path,typeof t==="string"&&same(H.fingerprint(t),member.binding));
 }
 add("bounded46 origins and15 current bodies",ctx.index.members.length===46&&ctx.carrier.manifest.length===15&&Object.keys(ctx.carrier.files).length===15);
 add("every current carrier body matches exact bound member",ctx.carrier.manifest.every(x=>ctx.carrier.files[x.path]===ctx.bodies[x.path]&&same(H.fingerprint(ctx.carrier.files[x.path]),x.binding)));
 const d=ctx.descriptor,a=ctx.authorMain,b=JSON.parse(ctx.bodies["DEPENDENCY_BINDINGS.json"]),reuse=JSON.parse(ctx.bodies["REUSE_AND_EXACT_INVERSE.json"]);
 add("descriptor source and full audit bindings",same(d.source,H.fingerprint(ctx.source))&&same(d.full_literal_audit,H.fingerprint(ctx.audit)));
 add("author main agrees with descriptor target bytes",same(a.source,d.source)&&same(a.full_literal_audit,d.full_literal_audit));
 add("current source remains source-only/native false",d.status==="SOURCE_ONLY_UNCOMPILED_GENUINE_REVIEW_REQUIRED"&&d.proof_accepted===false&&d.native_execution===false&&d.provider_execution===false);
 add("sole248 direct import pin exact",b.sole_direct_import.source.git_blob_sha1==="482e12fb7ca59cc0ccda570905d92b19295a28a0"&&b.sole_direct_import.current_genuine_review.git_blob_sha1==="37ed42ba65432423e504b0f62d31a035463de8af");
 add("actual published248 current peer retained without rerun",b.sole_direct_import.publication_commit==="a657f56d5fb69fada9c9aae40a02b4ef5cae659f"&&ctx.peer248.current_comparisons.total===176);
 add("controlled consumer is exact current242 repair",same(b.controlled_consumer.source,H.fingerprint(ctx.parent242))&&same(ctx.peer242.source,H.fingerprint(ctx.parent242)));
 add("242 audit unchanged exact9863",b.controlled_consumer.full_literal_audit.git_blob_sha1==="9863d0448f8d9a08f93f9981ccc2a5afb8ff3365"&&same(ctx.peer242.full_literal_audit,b.controlled_consumer.full_literal_audit));
 add("242 current85/9 source peer/publication exact",b.controlled_consumer.current_repair_peer.git_blob_sha1==="f7d9a11e7801cc290680a6fefa169c8c6921927f"&&b.controlled_consumer.current_repair_peer_publication==="593f2b63e5b391c5372589fe8f52737a52b917b9"&&ctx.peer242.current_comparisons===85&&ctx.peer242.manual_assessments===9);
 add("failed242 source preserved with native pending qualification",b.controlled_consumer.original_failed_source.git_blob_sha1==="ce794a52349bf91d520929232bfeb675c551c8cc"&&b.controlled_consumer.status==="CURRENT_TWO_EDIT_REPAIR_SOURCE_ONLY_NATIVE_PENDING_AT_PREPARATION");
 add("accepted13 exact source and admission pins",b.accepted_reflected_supplier.source.git_blob_sha1==="00ca1b40ccd21f4dea21788051cce2846d9bb1dd"&&b.accepted_reflected_supplier.actual_admission.git_blob_sha1==="4563518cf46a65120576a05a03315e7960a10ccb");
 add("accepted13 retains actual13-argument supplier and zero runs",b.accepted_reflected_supplier.explicit_arguments===13&&b.accepted_reflected_supplier.new_native_runs===0);
 const pds=U.decls(ctx.parent242),cds=U.decls(ctx.source),old=U.decls(ctx.bodies["dependencies/FourLowerFiniteExit_ORIGINAL_FAILED.lean.txt"]);
 add("current242 full three definition bodies equal failed preimage",pds.filter(x=>x.kind==="def").every(x=>old.find(y=>y.name===x.name)?.block===x.block));
 add("current242 generic public header equals failed preimage",pds.find(x=>x.name==="same_lower_four_low010_has_finite_matched_exit").header===old.find(x=>x.name==="same_lower_four_low010_has_finite_matched_exit").header);
 const normalizeBlock=s=>s.trimEnd()+"\n",rp=reuse.raw_step;
 add("raw-step original comes from complete current242",normalizeBlock(pds.find(x=>x.name==="lower_four_raw_step").block)===rp.complete_before);
 add("raw-step current comes from complete249",normalizeBlock(cds.find(x=>x.name==="lower_six_zero_raw_step").block)===rp.complete_after);
 add("raw-step exact six current edit groups",rp.groups.length===6);
 let forward=rp.complete_before,forwardUnique=true;
 for(const g of rp.groups){forwardUnique&&=forward.split(g.before).length-1===1;forward=forward.replace(g.before,g.after);}
 add("six-span whole forward equality with unique anchors",forwardUnique&&forward===rp.complete_after);
 let inverse=rp.complete_after,inverseUnique=true;
 for(const g of [...rp.groups].reverse()){inverseUnique&&=inverse.split(g.after).length-1===1;inverse=inverse.replace(g.after,g.before);}
 add("six-span whole inverse equality with unique anchors",inverseUnique&&inverse===rp.complete_before);
 add("exact old248 witness definition preimages",Object.entries(reuse.exact_parent_definition_preimages).every(([name,text])=>normalizeBlock(U.decls(ctx.parent248).find(x=>x.name===name).block)===text));
 const prefreeze=U.decls(ctx.bodies["history/PREFREEZE_UNUSED_LOCAL_DRAFT.lean.txt"]);
 add("prefreeze cleanup preserves both whole public headers",cds.filter(x=>x.kind==="theorem"&&!x.private).every(x=>prefreeze.find(y=>y.name===x.name)?.header===x.header));
 add("prefreeze cleanup preserves all five definitions",cds.filter(x=>x.kind==="def").every(x=>prefreeze.find(y=>y.name===x.name)?.block===x.block));
 add("source249 authority is source-only fence2 and no native grant",d.root_source_task.fence===2&&d.root_source_task.native_authority===false);
 add("author observer/preimage history retained",ctx.index.members.some(x=>x.path==="AUTHOR_OBSERVER_HISTORY.json")&&ctx.index.members.filter(x=>x.path.startsWith("history/LATE_AUTHORITY_PREIMAGE_")).length===4);
 return {schema:"p196-source249-current-independent-custody-and-inverse-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),historical_suites_executed:0,author_checker_executed:0};
}