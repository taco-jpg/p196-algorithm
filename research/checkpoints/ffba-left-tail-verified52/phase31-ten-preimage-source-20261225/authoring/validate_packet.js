function validatePacket(files,input,H) {
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
 const parse=p=>JSON.parse(files[p]); const hash=s=>H.sha256(s);
 ok("schema",input.schema==="p196-phase31-ten-preimage-validation-input/v1");
 ok("unique_inventory",new Set(input.members.map(r=>r.path)).size===input.members.length);
 for(const r of input.members){
  ok("exists:"+r.path,typeof files[r.path]==="string");
  ok("size:"+r.path,H.utf8(files[r.path]).length===r.utf8_bytes);
  ok("sha:"+r.path,hash(files[r.path])===r.sha256);
  ok("git:"+r.path,H.gitBlobOfText(files[r.path],H.utf8)===r.git_blob);
 }
 const reg=parse("registry.json"),dep=parse("dependency_bindings.json"),hdr=parse("complete_headers.json");
 const author=parse("author_source_report.json"),adopt=parse("supplier_status_adoption.json");
 const source=files[reg.source],ins=H.inspectLeanSource(source);
 ok("fixed_source_sha",hash(source)==="277ad35ed2068c2cf49e678b2eb112384b6f8e1a926f2b5a27e59230a9720d37");
 ok("fixed_source_size",H.utf8(source).length===11934);
 ok("registry_git",reg.git_blob===H.gitBlobOfText(source,H.utf8));
 ok("registry_imports",eq(reg.imports,ins.imports));
 ok("direct_imports",eq(dep.direct_imports,ins.imports));
 ok("three_audits",ins.audits.length===3&&eq(ins.audits,reg.endpoints));
 ok("full_four_headers",eq(ins.declarations,hdr.declarations)&&Object.keys(ins.declarations).length===4);
 ok("own_native_pending",reg.status==="SOURCE_ONLY_INDEPENDENT_PEER_AND_NATIVE_PENDING"&&dep.new_native_status==="PENDING");
 ok("no_missing_proofs",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(source));
 ok("fixed_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 for(const row of hdr.adopted_api_headers){
  const pi=H.inspectLeanSource(files[row.path]);
  ok("api_sha:"+row.name,hash(files[row.path])===row.source_sha256);
  ok("api_header:"+row.name,pi.declarations[row.name]?.header===row.header);
 }
 for(const row of hdr.complete_adopted_definitions){
  ok("definition_sha:"+row.name,hash(files[row.path])===row.source_sha256);
  ok("definition_full:"+row.name,files[row.path].includes(row.text));
 }
 const core=parse(dep.retained_accepted_context.core_path);
 ok("core_pin",hash(files[dep.retained_accepted_context.core_path])===dep.retained_accepted_context.core_sha256);
 ok("core_count",core.accepted_count===537&&core.pairs.length===537);
 ok("core_unique",new Set(core.pairs.map(r=>r.module)).size===537);
 ok("not_in_old_core",!core.pairs.some(r=>r.module===reg.module));
 ok("thirteen_accepted_snapshots",dep.accepted_base_support.length===13);
 for(const r of dep.accepted_base_support){
  const actual=core.pairs.find(x=>x.module===r.module);
  ok("accepted_tuple:"+r.module,eq(actual,r.tuple));
  ok("accepted_sha:"+r.module,hash(files[r.path])===r.source_sha256&&r.source_sha256===actual.source_sha256);
  ok("accepted_git:"+r.module,H.gitBlobOfText(files[r.path],H.utf8)===r.git_blob);
  ok("accepted_imports:"+r.module,eq(H.inspectLeanSource(files[r.path]).imports,r.imports)&&eq(r.imports,actual.imports));
 }
 ok("private_macro_source",files[dep.private_api.macro_source].includes(dep.private_api.macro)&&files[dep.private_api.macro_source].includes(dep.private_api.target_name));
 ok("private_full_header",H.inspectLeanSource(files[dep.private_api.target_source]).declarations[dep.private_api.target_name]?.header===dep.private_api.complete_header);
 for(const [which,prefix,tuple] of [
  ["following","suppliers/following_original_verified",dep.direct_original_native_verified_tuple],
  ["sources","suppliers/sources_original_verified",dep.prior_supplier_original_native_verified_tuple]]){
  const receipt=parse(prefix+"/receipt.json"),result=parse(prefix+"/original_result.json"),sourceText=files[prefix+"/source.lean"];
  const sp=dep.suppliers[which];
  ok(which+":same_original_source",hash(sourceText)===tuple.source_sha256&&sourceText===files[sp.source_path]);
  ok(which+":imports",eq(H.inspectLeanSource(sourceText).imports,tuple.imports));
  ok(which+":receipt_pin",hash(files[prefix+"/receipt.json"])===sp.receipt_sha256);
  ok(which+":receipt_identity",receipt.module===tuple.module&&receipt.source_sha256===tuple.source_sha256&&receipt.olean_sha256===tuple.object_sha256);
  ok(which+":receipt_pass",receipt.passed===true&&receipt.source_unchanged===true&&receipt.axiom_audit_passed===true);
  ok(which+":step_names",eq(receipt.steps.map(x=>x.name),["compile","official_kernel_replay"]));
  for(const s of receipt.steps){
   ok(which+":"+s.name+":exit0",s.exit_code===0);
   ok(which+":"+s.name+":log_pin",hash(files[prefix+"/"+s.log.split("/").pop()])===s.log_sha256);
  }
  ok(which+":same_result",result.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS"&&result.module===tuple.module&&result.source_sha256===tuple.source_sha256&&result.object_sha256===tuple.object_sha256&&result.receipt_sha256===sp.receipt_sha256);
  ok(which+":three_audits",Object.keys(receipt.axioms).length===3);
  ok(which+":standard_axioms",Object.values(receipt.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  ok(which+":audit_names",eq(Object.keys(receipt.axioms),H.inspectLeanSource(sourceText).audits));
 }
 ok("following_original_snapshot",files["suppliers/following_author/RootEightPhaseThirtyThreeTenFollowing.lean"]===files["suppliers/following_original_verified/source.lean"]);
 ok("following_peer_pin",hash(files[dep.suppliers.following.independent_peer_path])===dep.suppliers.following.independent_peer_sha256);
 ok("sources_peer_pin",hash(files[dep.suppliers.sources.full_peer_path])===dep.suppliers.sources.full_peer_sha256);
 ok("following_full_peer",parse(dep.suppliers.following.independent_peer_path).status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ok("sources_full_peer",parse(dep.suppliers.sources.full_peer_path).status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ok("honest_distinct_native_context",adopt.following.actual_execution_context.count===546&&adopt.unchanged_context.count===537&&adopt.unchanged_context.no_new_union_created===true);
 ok("historical_pending_retained",adopt.following.historical_pending_author_and_peer_fields_retained===true);
 ok("own_zero_runtime",Object.values(dep.own_calls).every(x=>x===0)&&Object.values(author.own_native_execution).every(x=>x===0)&&Object.values(adopt.own_execution).every(x=>x===0));
 const delta=parse("history/preflight_delta.json"),old=files["history/unexecuted_preflight_source_ba21.lean"];
 ok("old_preflight_sha",hash(old)===delta.original_sha256);
 ok("single_old_site",old.split(delta.old_text).length===2);
 ok("single_new_site",source.split(delta.new_text).length===2);
 ok("forward_exact",old.replace(delta.old_text,delta.new_text)===source);
 ok("inverse_exact",source.replace(delta.new_text,delta.old_text)===old);
 const oi=H.inspectLeanSource(old);
 ok("preflight_full_headers",eq(Object.fromEntries(Object.entries(oi.declarations).map(([k,v])=>[k,v.header])),Object.fromEntries(Object.entries(ins.declarations).map(([k,v])=>[k,v.header]))));
 ok("preflight_imports_audits",eq(oi.imports,ins.imports)&&eq(oi.audits,ins.audits));
 ok("preflight_no_native",delta.no_native_execution===true);
 const history=parse("history/pre_freeze_formula_correction.json");
 ok("conceptual_history",history.compiler_calls===0&&history.proof_queries===0&&history.frozen_source_affected===false);
 ok("four_actual_rows",eq(author.mathematical_contract.actual_rows,[[3,0,1,1,3,0,9],[3,0,6,0,12,1,9],[7,1,11,1,3,0,9],[7,1,16,0,12,1,9]]));
 const found=new Set();
 for(let s=0;s<=1;s++)for(let n=0;n<=18;n++)for(let c=0;c<=1;c++)for(let r=0;r<=1;r++){
  if(Math.floor((n+c)/10)!==s)continue;
  const u=n%10+(n+c)%10,q=Math.floor((u+r)/10),b=(u+s)%10+6-s+q;
  if(u>18||q>1||!(b===4||b===9))continue;
  found.add(JSON.stringify([3+4*s,s,n,c,u,q,b]));
 }
 ok("finite_scalar_crosscheck_only",eq([...found].sort(),author.mathematical_contract.actual_rows.map(x=>JSON.stringify(x)).sort()));
 for(const [name,needle] of Object.entries({
  full_terminal:"(hmap : phase32Prefix U=(10::b::S)++[16])",
  true_second_inlet:"digits K ((u+s)/10)++[8+exitCarry K ((u+s)/10)]",
  true_source_port:"(n+c)/10=s",
  true_output_port:"q=(u+r)/10",
  source_length:"have hAlen : A.length=S.length+2",
  suffix_length:"have hlen : S.length=T.length",
  residual:"phase32AfterSecond K u s=S++[16]",
  original_suffix:"K=N152CarrySeparation.NeutralRunInverse.aligned T (n/10) 0",
  retain_following:"TenFollowingTrace Q ∧ (Q 33).tail.headD 0=9 ∧ TenTracePreimage Q",
  retain_physical:"PhaseThirtyOneThirtyEightTrace Q ∧ TenFollowingTrace Q ∧",
  staged_head_state:"rw [h10] at hs",
  same_word:"have hQ33' : Q 33=10::9::S",
  nonempty_supplier:"exact hSne (List.length_eq_zero_iff.mp hz)"
 }))ok("source_boundary:"+name,source.includes(needle));
 return {schema:"p196-phase31-ten-preimage-author-data-validation/v1",status:"PASS_TEXT_HASH_METADATA_AND_FINITE_SCALAR_CROSSCHECKS",execution_context:"CLOUD_V8_TEXT_HASH_DATA_ONLY",checks_passed:checks.length,checks,source_sha256:hash(source),selected_modules:1,endpoints:3,accepted_base_snapshots:13,supplier_original_passes:2,own_compiler_calls:0,own_kernel_replay_calls:0,own_intake_calls:0,object_bytes_read:0,finite_scalar_check_is_not_a_lean_proof:true};
}
