function safeNegativeFixtures(base, H, B, checkerSource) {
  const hashGate='need(eq(H(record.text),record.identity),"full UTF8 identity "+name);';
  if(checkerSource.split(hashGate).length!==2)throw Error("exact hash-gate boundary");
  const semanticSource=checkerSource.replace(hashGate,"");
  const run=Function(semanticSource+";return checkSafeAncestry;")();
  const cases=[
    ["parent_not_validated",i=>{i.part02_copy_validated=false}],
    ["current_count23",i=>{i.providers.count=23}],
    ["unused_copy",i=>{i.providers.unused_providers=1}],
    ["missing_safe",i=>{i.providers.compiled_proof_providers.pop()}],
    ["different_safe_object",i=>{i.provider.object.git_blob="0".repeat(40)}],
    ["replayed_provider",i=>{i.provider.compiler_invocations_in_current_context=1}],
    ["wrong_legacy_checker_flag",i=>{i.providers.accepted_pairs[0].separate_official_object_checker=true}],
    ["receipt_rejected",i=>mut(i,"original_receipt",x=>{x.status="REJECTED"})],
    ["receipt_second_entry",i=>mut(i,"original_receipt",x=>{x.invocations=2})],
    ["source_body_changed",i=>mut(i,"original_receipt",x=>{x.exact_source_utf8+="\n"})],
    ["runtime_owner_replaced_live",i=>mut(i,"original_manifest",x=>{x.owner_anchor=8302706624})],
    ["checker_failed",i=>mut(i,"original_receipt",x=>{x.stages.official_checker.exit_code=1})],
    ["compile_timeout",i=>mut(i,"original_receipt",x=>{x.stages.compile.wall_timeout=true})],
    ["import_driver_changed",i=>mut(i,"original_receipt",x=>{x.imported_audit_source_utf8+="\n"})],
    ["same_object_lost",i=>mut(i,"original_receipt",x=>{x.object_versions[0].identity.git_blob="0".repeat(40)})],
    ["inline_sorryAx",i=>mut(i,"original_receipt",x=>{x.inline_axiom_audit.reports[0].axioms.push("sorryAx")})],
    ["import_order_changed",i=>mut(i,"original_receipt",x=>{x.imported_axiom_audit.reports.reverse()})],
    ["binding_owner_live",i=>mut(i,"original_receipt",x=>{x.original_entry.binding.owner_anchor=8302706624})],
    ["binding_extra_field",i=>mut(i,"original_receipt",x=>{x.original_entry.binding.extra=true})],
    ["runner_created_binding",i=>mut(i,"original_receipt",x=>{x.original_entry.created_by_this_controller=true})],
    ["original_create_update",i=>mut(i,"original_actual_authority",x=>{x.original_successes[2].arguments.sha="0".repeat(40)})],
    ["original_commit_two_files",i=>mut(i,"original_actual_authority",x=>{x.original_successes[2].full_creation_commit.files.push(x.original_successes[2].full_creation_commit.files[0])})],
    ["admission_three_successes",i=>mut(i,"original_actual_authority",x=>{x.rendered.admission.entries.pop()})],
    ["summary_native_zero",i=>mut(i,"terminal_summary",x=>{x.targets[2].invocations=0})],
    ["summary_binding_removed",i=>mut(i,"terminal_summary",x=>{delete x.root_bindings[base.provider.source.git_blob]})],
    ["adoption_extra_accepted",i=>mut(i,"adoption",x=>{x.accepted_targets.push(x.accepted_targets[0])})],
    ["adoption_wrong_target",i=>mut(i,"adoption",x=>{x.accepted_targets[0].index=2})],
    ["terminal_wrapper_error",i=>mut(i,"terminal_metadata",x=>{x.run.isError=true})],
    ["terminal_wrapper_not_content",i=>mut(i,"terminal_metadata",x=>{x.run=x.run.structuredContent})],
    ["terminal_wrong_head",i=>mut(i,"terminal_metadata",x=>{const v=JSON.parse(x.run.structuredContent.content);v.head_sha="0".repeat(40);x.run.structuredContent.content=JSON.stringify(v)})],
    ["artifact_wrong_digest",i=>mut(i,"terminal_metadata",x=>{const v=JSON.parse(x.artifacts.structuredContent.content);const c=v.artifacts.find(z=>z.id===18454229482);c.digest="sha256:"+"0".repeat(64);x.artifacts.structuredContent.content=JSON.stringify(v)})],
    ["transport_manifest_not_frozen",i=>mut(i,"transport_manifest",x=>{x.status="PREPARED"})],
    ["transport_wrong_artifact",i=>mut(i,"transport",x=>{x.artifact_id++})],
    ["transport_proof_replay",i=>mut(i,"transport",x=>{x.compiler_invocations=1})],
    ["transport_extra_request",i=>mut(i,"transport",x=>{x.requests.push(x.requests[3])})],
    ["redirect_authorization",i=>mut(i,"transport",x=>{x.requests[3].authorization_attached=true})],
    ["physical_wrong_commit",i=>mut(i,"physical",x=>{x.physical_commit="0".repeat(40)})],
    ["physical_new_proof",i=>mut(i,"physical",x=>{x.new_proof_execution=true})],
    ["physical_flag_only_no_bytes",i=>mut(i,"physical",x=>{x.full_file_readback.structuredContent.content="AA=="})],
    ["historical_pending_erased",i=>mut(i,"reconstruction",x=>{x.physical_readback_pending=false})]
  ];
  function mut(i,name,f){const x=JSON.parse(i.texts[name].text);f(x);i.texts[name]={identity:i.texts[name].identity,text:JSON.stringify(x,null,2)+"\n"};}
  const results=[];
  for(const [name,edit] of cases){const i={...base,texts:{...base.texts},provider:JSON.parse(JSON.stringify(base.provider)),providers:JSON.parse(JSON.stringify(base.providers))};edit(i);let rejected=false,reason=null;try{run(i,H,B)}catch(e){rejected=true;reason=e.message}results.push({name,rejected,reason});if(!rejected)throw new Error("semantic mutant accepted: "+name);}
  return {schema:"P196_SAFE_ANCESTRY_RECORD_SEMANTIC_NEGATIVES_V1",status:"PASS",count:results.length,results,qualification:"The standalone whole-text pin gate is omitted only in this fixture harness to exercise the actual subsequent record predicates. All complete original text pins were independently verified by the positive invocation. Production Python retains every pin and predicate.",python_execution:false};
}
