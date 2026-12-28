(function validateCopy371Metadata(F){
const q=p=>JSON.parse(F[p]),rows=[],ok=(name,pass,detail)=>{rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>{const s=v=>Array.isArray(v)?v.map(s):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,s(v[k])])):v;return eq(s(a),s(b));};
const core=q("core710.json"),old=q("history/core707.json"),sel=q("selected371_pairs.json"),prior=q("prior_selected370_pairs.json"),cl=q("accepted371_closure.json"),cat=q("current371_provider_catalog.json"),oldcat=q("original657_provider_catalog.json"),plan=q("original657_target_plan.json"),root=q("root_authority/original657_root_intake.json"),closure=q("root_authority/original657_original_closure.json"),batch=q("root_authority/original657_batch_projection.json"),accept=q("original657_acceptance_projection.json"),artifact=q("retained_artifact_metadata.json"),pub=q("root_authority/publication_commit.json"),state=q("root_authority/ROOT_STATE_181.json");
ok("authority710",core.accepted_count===710&&core.pairs.length===710&&old.accepted_count===707);
for(let i=0;i<707;i++)ok("prior_core_position_"+(i+1),same(core.pairs[i],old.pairs[i]));
ok("frozen_commit",pub.sha==="dc12c3299bdb63ee9ebe6a457977eb3eca5b89fd"&&pub.tree.sha==="d736b1c59048ce5bb8ba760a063f5ecae59fb642");
ok("published_core",state.accepted_count===710&&state.core.git_blob==="09e8acb5d240a3e5e5420cf3c0b4644652864cfa");
ok("Root180_adopted",root.schema==="p196-root-native657-strict-original-intake/v1"&&root.status==="PASS_VERIFIED_PREFIX_ONLY_ACCEPTED"&&root.checks_count===180&&root.passed===180&&root.failed.length===0&&root.checks.every(x=>x.pass===true));
ok("Root180_three_prefix",root.accepted_before===707&&root.accepted_after===710&&same(root.admitted.map(x=>x.ordinal),[708,709,710])&&root.completed_observed===3&&root.attempts_observed===4);
ok("closure_pre_intake_snapshot",closure.schema==="p196-root-native657-original-endpoint-closure/v1"&&closure.intake==="PENDING_CORRECTED_VALIDATOR"&&closure.accepted_core.git_blob==="d8406af1fd87035f59b8d4f5242be8f39fcf1b98");
ok("closure_once_permanent",closure.activation_calls===1&&closure.original_calls===1&&closure.originals_closed_through===657&&closure.endpoint_closed_before_dispatch&&closure.reacquisition_forbidden&&closure.raw_full_readback&&closure.decoded_full_readback);
ok("closure_identities",same(closure.raw,root.original.raw)&&same(closure.decoded,root.original.log)&&same(closure.acquisition_intent,root.original.intent)&&closure.candidate===root.original.candidate);
ok("artifact_current657",same(artifact,root.artifact)&&artifact.id===18013788981&&artifact.size_in_bytes===1376035465&&artifact.digest==="sha256:795034e516f72896f4b1a119fb8d2cd02b16af7647dfe947e08225736834c814");
ok("artifact_run",artifact.workflow_run.id===52207590636&&artifact.workflow_run.head_sha==="261f65f1e4d4d55e909a4123e34e9dc6a72368e9");
ok("batch_distinct_result_projection",core.new_original_console_projection_sha256==="cc0602a8b3854f4f08bd0a3d1ccaf323f88d953edba8d8e2522abf7659572fce"&&core.new_original_result_declared_sha256===batch.original_result_sha256&&core.new_original_console_projection_sha256!==batch.original_result_sha256&&core.new_original_batch_receipt_sha256===core.root_original_intake_sha256);
ok("batch_three_success_four_attempts",batch.builder_call_attempts===4&&batch.completed_targets.length===3&&batch.active_target.position===4&&same(batch.completed_targets,accept.successful_targets));
ok("exact_executed_plan",plan.targets.length===24&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===155&&plan.accepted_catalog_unchanged===707);
ok("old370_exact_catalog",prior.length===370&&same(prior,oldcat.providers.original656)&&prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===306291128);
ok("two_source_roots",plan.paths.new_target_work_child==="p196_native657_middle_fifteen"&&plan.paths.provider_work_children.original656==="p196_native657_original656_copy370");
const am=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}])),pm=new Map(prior.map(r=>[r.module,r])),newm=new Map(batch.completed_targets.map(r=>[r.module,r])),picked=new Set(sel.map(r=>r.module)),groups={};
ok("selected_unique371",sel.length===371&&picked.size===371);
ok("catalog_selected_literal",cat.schema==="p196-native658-exact371-provider-catalog/v1"&&cat.current_tuple_authority===710&&cat.selected_pairs===371&&cat.union_pairs===371&&same(cat.historical_provider_authorities,{original657:710})&&same(cat.providers,{original657:sel})&&cat.excluded_superset_modules.length===0);
ok("closure_literal",cl.current_authority===710&&cl.accepted_pairs===371&&cl.maximum_ordinal===710&&same(cl.pairs,sel.map(({ordinal,module,imports,source_sha256,object_sha256})=>({ordinal,module,imports,source_sha256,object_sha256}))));
let last=0,total=0;const emitted=new Set();
for(const r of sel){
const id=r.ordinal,prefix="tuple_"+id+"_",actual=am.get(r.module),n=newm.get(r.module),p=pm.get(r.module),origin=n||p,rootPath=n?"p196_native657_middle_fifteen/lean":"p196_native657_original656_copy370/lean";
ok(prefix+"authority",!!actual&&same({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256},actual));
ok(prefix+"ordinal_order",Number.isInteger(id)&&id>last&&id<=710);last=id;
ok(prefix+"original_location",r.original_location===rootPath);
ok(prefix+"provenance",r.provenance===(n?"ORIGINAL657_ACCEPTED_SELECTED_PREFIX":"ORIGINAL657_SELECTED370_PROVIDER_COPY_INPUT"));
groups[r.provenance]=(groups[r.provenance]||0)+1;
ok(prefix+"prior_or_admitted",n?[709,710].includes(id)&&id===707+n.position:!!p&&id<=707&&same(["ordinal","module","imports","source_sha256","object_sha256"].map(k=>r[k]),["ordinal","module","imports","source_sha256","object_sha256"].map(k=>p[k])));
ok(prefix+"imports_closed",r.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));emitted.add(r.module);
for(const kind of ["source","object"]){
const b=r[kind],ext=kind==="source"?".lean":".olean",rel=r.module.replaceAll(".","/")+ext,expectedSize=n?(kind==="source"?plan.targets[n.position-1].source_bytes:n.object_bytes):p[kind].bytes;
ok(prefix+kind+"_path",b.relative===rel&&b.archive_suffix===rootPath+"/"+rel&&b.original_absolute_path==="/home/runner/work/_temp/"+rootPath+"/"+rel);
ok(prefix+kind+"_bytes",b.bytes===expectedSize&&b.bytes>0&&b.bytes<=67108864&&b.sha256===r[kind+"_sha256"]);total+=b.bytes;
ok(prefix+kind+"_unobserved_identity",b.mode==="0444"&&b.full_archive_member===null&&b.crc32===null&&b.archive_mode===null&&b.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
}
}
ok("selected_groups",same(groups,{ORIGINAL657_SELECTED370_PROVIDER_COPY_INPUT:369,ORIGINAL657_ACCEPTED_SELECTED_PREFIX:2}));
ok("selected_total",total===307040533&&total+560416578===867457111&&371*2+1===743);
ok("excluded706_still_accepted",core.pairs[705].module.includes("ActualEarlyTrace")&&!picked.has(core.pairs[705].module)&&pm.has(core.pairs[705].module));
ok("excluded708_still_accepted",core.pairs[707].module.includes("ActualSecondStates")&&!picked.has(core.pairs[707].module)&&newm.has(core.pairs[707].module));
ok("selected_exact_difference",same(sel.map(r=>r.module),[...prior.filter(r=>r.ordinal!==706),...sel.filter(r=>r.ordinal>=709)].sort((a,b)=>a.ordinal-b.ordinal).map(r=>r.module)));
for(let i=0;i<3;i++){const a=root.admitted[i],b=batch.completed_targets[i],p=plan.targets[i],receipt=q("root_authority/original657_success"+(i+1)+"_builder_receipt.json");ok("prefix_"+(i+1)+"_exact",a.ordinal===708+i&&a.module===p.module&&a.source_git_blob===p.source_git_blob&&a.source_bytes===p.source_bytes&&a.object_bytes===b.object_bytes&&same(a.original_builder_result,b.original_builder_result)&&same(receipt,b.original_builder_result)&&same(a.original_builder_receipt,b.original_builder_receipt));}
const fail=batch.active_target,fr=q("root_authority/original657_failed4_builder_receipt.json");
ok("failed4_preserved",same(fr,fail.original_builder_result)&&same(fr,root.first_failure.original_builder_result)&&same(fail.original_builder_receipt,root.first_failure.original_builder_receipt)&&fail.position===4&&fail.module===plan.targets[3].module&&fr.passed===false&&fr.steps.length===1&&fr.steps[0].exit_code===1&&!picked.has(fail.module));
ok("unattempted20_preserved",root.unattempted.length===20&&same(root.unattempted.map(r=>r.module),plan.targets.slice(4).map(r=>r.module))&&same(root.unattempted.map(r=>r.position),Array.from({length:20},(_,i)=>i+5)));
return rows;
})
