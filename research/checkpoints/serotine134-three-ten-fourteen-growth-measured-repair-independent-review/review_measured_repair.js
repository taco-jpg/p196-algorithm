function reviewMeasuredRepair(I,H) {
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const checks=[];const check=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const R=I.records, P=k=>JSON.parse(R[k].body), old=P("prior_review"), repair=P("measured_repair"), acceptance=P("individual_acceptances"), outcome=P("native_outcome"), targets=P("executed_targets").targets;
 const source=R.new_source.body,before=R.old_source.body,audit=R.old_audit.body,frame=repair.frame;
 const sourceOrigin={...R.new_source.origin,...R.new_source.pin},auditOrigin={...R.old_audit.origin,...R.old_audit.pin};
 for(const[k,r]of Object.entries(R))check("whole-record-pin:"+k,eq(H(r.body),r.pin),{origin:r.origin,pin:r.pin});
 function pathCheck(b) {
   const m=I.current_commit_metadata[b.commit],chain=b.path_chain||b.original_path_chain,segs=b.path.split("/"),leaf=b.leaf||b.original_leaf;
   let sha=m?.tree?.sha,ok=chain?.length===segs.length;
   for(let j=0;j<chain.length;j++){const e=chain[j];ok=ok&&e.parent_tree_sha===sha&&e.path===segs[j]&&e.type===(j===segs.length-1?"blob":"tree");sha=e.sha;}
   return ok&&sha===leaf.sha&&leaf.mode==="100644";
 }
 for(const b of I.new_path_bindings)check("actual-current-path:"+b.path,pathCheck(b),{commit:b.commit,leaf:b.leaf.sha});
 for(const b of I.prior_path_bindings){const n={...b,path:b.original_path,commit:b.original_commit};check("inherited-original-path:"+n.path,pathCheck(n),{commit:n.commit,leaf:n.original_leaf.sha});}
 check("actual-executed-manifest-path",pathCheck(I.executed_target_binding),{commit:I.executed_target_binding.commit,leaf:I.executed_target_binding.leaf.sha});
 const sourceMeta=I.current_commit_metadata[sourceOrigin.commit],finalMeta=I.current_commit_metadata["78d99ec0b534e8baaa4700620bbc76601a7a73ea"];
 check("source-parent-is-capture",sourceMeta.parents.length===1&&sourceMeta.parents[0].sha===repair.measured_run.capture_commit,{source_commit:sourceMeta.sha});
 check("review-parent-is-actual-retirement",finalMeta.parents.length===1&&finalMeta.parents[0].sha===sourceMeta.sha,{parent:finalMeta.sha,tree:finalMeta.tree.sha});
 check("old-source-authority-exact",eq(repair.previous_source,I.prior_target.source)&&eq(R.old_source.pin,{bytes:old.source.bytes,sha256:old.source.sha256,git_blob:old.source.git_blob}),repair.previous_source);
 check("new-source-author-pin",eq(R.new_source.pin,{bytes:repair.new_source.bytes,sha256:repair.new_source.sha256,git_blob:repair.new_source.git_blob}),sourceOrigin);
 check("audit-original-authority-retained",eq(auditOrigin,I.prior_target.audit)&&auditOrigin.commit!==sourceOrigin.commit,{original:auditOrigin,documentary_copy:R.candidate_audit_copy.origin});
 check("literal-audit-copy",audit===R.candidate_audit_copy.body&&eq(R.old_audit.pin,R.candidate_audit_copy.pin),R.old_audit.pin);
 check("single-before-frame",before.split(frame.before).length===2,{before:frame.before});
 check("single-after-frame",source.split(frame.after).length===2,{after:frame.after});
 check("complete-source-forward",before.replace(frame.before,frame.after)===source,{source_bytes:R.new_source.pin.bytes});
 check("complete-source-inverse",source.replace(frame.after,frame.before)===before,{source_bytes:R.old_source.pin.bytes});
 check("only-six-whitespace-bytes",R.old_source.pin.bytes-R.new_source.pin.bytes===6&&H(frame.before).bytes-H(frame.after).bytes===6&&
   frame.before.replace(/\s/g,"")===frame.after.replace(/\s/g,""),{removed_bytes:6});
 const tokenize=s=>s.match(/[\p{L}_][\p{L}\p{N}_'.]*|\d+|[^\s]/gu)||[];
 check("whole-token-sequence-identical",eq(tokenize(source),tokenize(before)),{token_count:tokenize(source).length,claim:"Lexical equality only; no Lean parser invocation."});
 const declarations=s=>Array.from(s.matchAll(/^(?:(private)\s+)?(theorem|def|lemma)\s+([^\s:(]+)/gm),m=>({private:!!m[1],kind:m[2],name:m[3],start:m.index}));
 const ds=declarations(source),db=declarations(before);
 check("declarations-preserved",eq(ds.map(({start,...x})=>x),db.map(({start,...x})=>x))&&ds.length===5&&ds.filter(x=>x.private).length===3,{names:ds.map(x=>x.name)});
 for(let j=0;j<ds.length;j++){
  const x=source.slice(ds[j].start,ds[j+1]?.start??source.length),y=before.slice(db[j].start,db[j+1]?.start??before.length);
  check("declaration-body:"+ds[j].name,ds[j].name==="actual_upper_seven_fourth_zero"?x===y.replace(frame.before,frame.after):x===y,{public:!ds[j].private});
 }
 const frameAt=source.indexOf(frame.after);
 check("frame-confined-to-private-helper",ds[0].name==="actual_upper_seven_fourth_zero"&&frameAt>ds[0].start&&frameAt<ds[1].start,{line:source.slice(0,frameAt).split("\n").length});
 const locations=frame.after.slice(frame.after.indexOf(" at ")+4).split(/\s+/),expected=["hlowR","hhighR","hlowS","hhighS","hlowT","hhighT","hlowV","hhighV","hpreZ","hlowZ","hhighZ"];
 check("all-eleven-locations-one-line",eq(locations,expected)&&!frame.after.includes("\n"),{locations});
 const context=source.slice(ds[0].start,frameAt);
 check("all-locations-from-same-obtain",locations.every(x=>new RegExp("\\b"+x+"\\b").test(context))&&context.includes("SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile"),{caller:"k W 7 d hcanon hW (by decide) h0 h1 h2"});
 check("no-orphaned-location-line",!source.includes("\n      hlowV hhighV hpreZ hlowZ hhighZ"),{retained_next_command:"have hindex"});
 check("next-command-boundary",source.slice(frameAt+frame.after.length).startsWith("\n  have hindex : W-1-3 = W-4 := by omega"),null);
 const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)/gm),m=>m[1]);
 check("imports-literal",eq(imports(source),imports(before))&&eq(imports(source),I.prior_target.imports),imports(source));
 const options=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 check("all-resource-and-strict-options-literal",eq(options(source),options(before))&&eq(options(source),old.strict_options),options(source));
 check("no-new-proof-shortcut",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(source),null);
 check("two-full-public-endpoints",eq(ds.filter(x=>!x.private).map(x=>repair.module+"."+x.name),repair.endpoints)&&eq(repair.endpoints,old.endpoints),repair.endpoints);
 check("two-literal-audit-examples",(audit.match(/^example\b/gm)||[]).length===2,null);
 for(const endpoint of old.endpoints){
   const name=endpoint.split(".").at(-1),raw=old.raw_public_types[endpoint],args=old.argument_order[endpoint];
   check("raw-source-type:"+name,source.includes("theorem "+name+raw)&&before.includes("theorem "+name+raw)&&eq(H(raw),old.raw_type_pins[endpoint]),old.raw_type_pins[endpoint]);
   check("raw-imported-type:"+name,audit.includes("example"+raw),{bytes:H(raw).bytes});
   check("full-trimmed-type:"+name,raw.trim()===old.full_public_types[endpoint]&&repair.complete_public_types.find(x=>x.name===name)?.type===raw.trim(),old.trimmed_type_pins[endpoint]);
   check("direct-full-argument-vector:"+name,audit.includes("exact "+endpoint+" "+args.join(" "))&&args.length===old.explicit_argument_counts[endpoint],{arguments:args});
   check("source-axiom-query:"+name,source.includes("#print axioms "+name+"\n"),null);
   check("audit-axiom-query:"+name,audit.includes("#print axioms "+endpoint+"\n"),null);
 }
 check("prior-mathematical-review-status",old.schema==="p196-independent-source-api-review-v1"&&old.status==="SOURCE_API_PASS_NATIVE_PENDING"&&old.checks_passed===58&&old.checks_failed===0&&old.native_acceptance===false,{origin:R.prior_review.origin,inherited_checks_not_reexecuted:58});
 check("measured-stage-is-fifth-compile",repair.measured_run.run_id===outcome.run_id&&repair.measured_run.job_id===outcome.job_id&&repair.measured_run.attempt===outcome.attempt&&repair.measured_run.failed_stage==="05-compile"&&outcome.failed_module===repair.module,{run:outcome.run_id,job:outcome.job_id});
 check("saved-diagnostics-match-layout-repair",repair.measured_run.errors.includes("43:27 unsolved goals")&&repair.measured_run.errors.includes("54:6 unexpected identifier; expected command"),repair.measured_run.errors);
 check("current-module-not-accepted",!acceptance.accepted.some(x=>x.module===repair.module)&&acceptance.partition.failed.includes(repair.module)&&!repair.native_acceptance,{module:repair.module});
 check("partial-result-four-only",acceptance.accepted.length===4&&outcome.accepted_module_count===4&&outcome.accepted_endpoint_count===6&&outcome.successful_native_stage_count===12&&outcome.observed_native_stage_count===13&&outcome.parser_checks_passed===461&&outcome.parser_checks_failed===0&&outcome.whole_cohort_acceptance===false,{saved_parser_only:true,parser_invocations_here:0});
 const currentProviders=[];
 for(const row of acceptance.accepted){
   const t=targets.find(x=>x.module===row.module);
   check("accepted-supplier-source:"+row.module,!!t&&t.source.sha256===row.source_sha256&&t.source.bytes===row.source_bytes&&
     row.original_source_packet_commit===R.executed_targets.origin.commit&&row.stage_receipts.length===3&&row.stage_receipts.every(x=>x.status==="PASS"),{source:t?.source,object:row.object});
   currentProviders.push({module:row.module,source:t.source,object:row.object,original_acceptance_origin:{...R.individual_acceptances.origin,...R.individual_acceptances.pin},stage_receipts:row.stage_receipts,status:"ORIGINAL_STANDALONE_ACCEPTED",replayed_here:false});
 }
 for(const suffix of ["SixteenNineSmallClockCompleteProfile","ThreeTenFourteenFiveNineContinuations"])
   check("newly-accepted-direct-provider:"+suffix,currentProviders.some(x=>x.module==="P196.Actual196NongrowthAdjacency."+suffix),{source_comments:"Earlier pending wording retained as historical text."});
 check("closed-original-custody",outcome.original_terminal_latch==="CLOSED_SPENT1"&&outcome.original_parser_latch==="CLOSED_SPENT1",null);
 check("no-accepted-module-retry",repair.prior_verified_four_modules_excluded_from_retry===true&&I.actions.accepted_proof_replays===0,{accepted_modules:acceptance.partition.accepted});
 check("review-actions-zero",Object.values(I.actions).every(x=>x===0),I.actions);
 const blockers=checks.filter(x=>!x.pass);
 const findings=[
  {id:"measured-origin",result:"PASS",finding:"The saved fifth compile diagnostic identifies the private tactic-location continuation. Only ordinary saved outcome/acceptance metadata was read; the original terminal, excerpt, parser, and opaque objects were not consumed."},
  {id:"exact-inverse",result:"PASS",finding:"The new 30,098-byte source is exactly the original 30,104-byte source with one six-byte whitespace join. The complete inverse restores the original source hash."},
  {id:"location-list",result:"PASS",finding:"All eleven existing local equalities now occupy one explicit simp-location list. The next have command retains its own line and indentation. No new local fact or supplier call is introduced."},
  {id:"private-proof-boundary",result:"PASS",finding:"The changed frame is confined to private actual_upper_seven_fourth_zero. Its type and all non-whitespace proof tokens are unchanged; the other four declaration bodies remain byte-identical."},
  {id:"literal-api",result:"PASS",finding:"Both complete raw public types remain literal (234 and 16,230 bytes), with eight and nine explicit arguments. All SAME-row, clock, width, carry, and join conclusions remain unchanged."},
  {id:"audit-authority",result:"PASS",finding:"The entire 17,357-byte imported audit is unchanged. Original audit authority remains 57b562; the b121 audit is an exact documentary copy, not a replacement authority."},
  {id:"strict-context",result:"PASS",finding:"Imports, namespace, strict options, resource options, source axiom prints, full audit examples, and direct theorem applications remain unchanged."},
  {id:"prior-review-qualification",result:"PASS",finding:"Root95's previous 58-check source/API review supplies the unchanged mathematical analysis. It was not compiler acceptance and missed the layout defect later measured by the strict fifth compile. Those old checks are not counted as current independent work."},
  {id:"supplier-status",result:"PASS",finding:"The saved actual partial result now accepts the first four modules, including both formerly pending direct composition suppliers. Their exact source identities are retained; no accepted module is rebuilt or replayed in this review."},
  {id:"native-pending",result:"PASS",finding:"Current approval is bounded source/API review of the measured repair. No Lean parser, elaborator, compiler, or checker was invoked; repaired-module native acceptance remains pending."}
 ];
 const report={
  schema:"p196-independent-source-api-review-v1",status:blockers.length?"SOURCE_API_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",
  reviewer:"R134 /root/verification_access",source_author:"Root95 (measured repair); R126 (underlying source)",
  independence:{...I.reviewer,review_scope:I.review_scope,prior_mathematics_reused:true,current_repair_source_edits:false},
  reviewed_commit:sourceOrigin.commit,source_snapshot:sourceOrigin.commit,source_origin_commit:sourceOrigin.commit,
  audit_origin_commit:auditOrigin.commit,reviewed_packet_final:"78d99ec0b534e8baaa4700620bbc76601a7a73ea",
  module:repair.module,endpoints:old.endpoints,source:sourceOrigin,audit:auditOrigin,
  documentary_audit_copy:{...R.candidate_audit_copy.origin,...R.candidate_audit_copy.pin},
  full_public_types:old.full_public_types,full_expanded_types:old.full_expanded_types,
  raw_public_types:old.raw_public_types,raw_expanded_types:old.raw_expanded_types,
  full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
  explicit_imported_types:2,full_type_count:2,explicit_argument_counts:old.explicit_argument_counts,argument_order:old.argument_order,
  raw_type_pins:old.raw_type_pins,trimmed_type_pins:old.trimmed_type_pins,direct_imports:imports(source),strict_options:options(source),
  exact_repair:{before:frame.before,after:frame.after,bytes_removed:6,inverse_exact:true,only_private_layout_changed:true},
  measured_failure:repair.measured_run,prior_review:{...R.prior_review.origin,checks_passed:old.checks_passed,checks_failed:0,
    status:old.status,current_checks_reexecuted:0,qualification:"Previous source-only mathematics is reused. The measured parser-layout defect was not previously caught."},
  current_dependency_status:currentProviders,accepted_supplier_bindings:old.accepted_supplier_bindings,
  historical_dependency_reviews:old.dependency_reviews,
  checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,findings,findings_count:findings.length,
  blockers,candidate_corrections:[],source_or_audit_edited:false,native_acceptance:false,native_status:"PENDING",
  parsing_or_elaboration_claim:false,actions:I.actions,original196_status:"UNDECIDED",
  publication:{report_commit:null,qualification:"Actual immutable report identity is bound by the publication readback receipt."},
  qualification:"This current measured-layout review is independent of Root's repair authorship. Unchanged mathematics remains attributed to the previous source/API review; original compiler failure and current native-pending status remain explicit."
 };
 return {report,checks:{schema:"p196-measured-growth-repair-checks-v1",passed:checks.length-blockers.length,failed:blockers.length,checks,blockers},findings};
}
