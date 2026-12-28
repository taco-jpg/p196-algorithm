return function(H,S,F,constructionPin){
  const files={...S.files}, old=S.files, checks=[];
  const clone=x=>JSON.parse(JSON.stringify(x));
  const render=x=>JSON.stringify(x,null,2)+"\n";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=x=>H.pinText(x);
  const put=(p,x)=>{const raw=typeof x==="string"?x:render(x); files[p]={raw,pin:pin(raw)};};
  const desc=p=>({path:p,...files[p].pin});
  const ck=(id,pass,evidence)=>{checks.push({id,status:pass?"PASS":"FAIL",evidence});};
  const history="history/CANONICAL12184-PEER-C01";
  const meta="metadata/CANONICAL12184-PEER-C01";
  const changedExpected=["plan.json","run_first_compile.py","metadata/program_source_derivations.json","metadata/named_dispatch_fields.json","activation_dispatch_contract.json","metadata/runtime_review_consumer_requirements.json","source_manifest.json","review_request.json","owned_decoder/review_request.json"];
  for(const p of changedExpected)files[history+"/before/"+p]=old[p];
  files[history+"/finding.json"]={raw:F.raw,pin:F.pin};
  const before=JSON.parse(old["plan.json"].raw), after=clone(before);
  for(const f of F.data.facts){
    const [a,b]=f.selector;
    ck("observed:"+f.selector.join("/"),after[a][b]===f.observed,{observed:after[a][b],expected:f.observed});
    after[a][b]=f.required;
  }
  put("plan.json",after);
  const inverse=clone(after);
  for(const f of F.data.facts)inverse[f.selector[0]][f.selector[1]]=f.observed;
  ck("four_scalar_inverse",render(inverse)===old["plan.json"].raw,{before:old["plan.json"].pin,after:files["plan.json"].pin});
  for(const f of F.data.facts)ck("corrected:"+f.selector.join("/"),after[f.selector[0]][f.selector[1]]===f.required,f);
  const dec=old["owned_decoder/decode_owned_original.js"].pin, prod=old["print_retained_diagnostics.py"].pin;
  ck("nested_decoder_whole_identity",after.owned_stdout_decoder.bytes===dec.bytes&&after.owned_stdout_decoder.sha256===dec.sha256&&after.owned_stdout_decoder.git_blob===dec.git_blob,{current:dec});
  ck("nested_producer_digest",after.stdout_diagnostic.sha256===prod.sha256,{current:prod});
  ck("top_level_decoder_nested_agree",after.owned_decoder_source_sha256===after.owned_stdout_decoder.sha256,{sha256:dec.sha256});
  ck("top_level_producer_nested_agree",after.stdout_producer_sha256===after.stdout_diagnostic.sha256,{sha256:prod.sha256});
  const oldLiteral="PLAN_SHA = '"+old["plan.json"].pin.sha256+"'";
  const newLiteral="PLAN_SHA = '"+files["plan.json"].pin.sha256+"'";
  const oldCode=old["run_first_compile.py"].raw;
  ck("one_PLAN_SHA_assignment",oldCode.split(oldLiteral).length-1===1,{count:oldCode.split(oldLiteral).length-1});
  put("run_first_compile.py",oldCode.replace(oldLiteral,newLiteral));
  ck("coordinator_inverse",files["run_first_compile.py"].raw.replace(newLiteral,oldLiteral)===oldCode,{before:old["run_first_compile.py"].pin,after:files["run_first_compile.py"].pin});
  const stage={path:"run_first_compile.py",before:old["run_first_compile.py"].pin,after:files["run_first_compile.py"].pin,operations:[{old:oldLiteral,replacement:newLiteral,count:1,label:"C01 bind the corrected four-scalar plan"}],operation_count:1,substitution_count:1,inverse_exact:true,subject_evaluated:false};
  const derivatives=JSON.parse(old["metadata/program_source_derivations.json"].raw);
  const row=derivatives.programs.find(x=>x.path==="run_first_compile.py");
  row.stages.push(stage); row.current=files["run_first_compile.py"].pin;
  derivatives.final_binding_operations+=1; derivatives.final_binding_substitutions+=1;
  derivatives.narrow_metadata_correction={finding:F.pin,before_publication:F.data.subject.commit,exact_additional_operations:1,exact_additional_substitutions:1,retained_prior_stages_unreplayed:true};
  put("metadata/program_source_derivations.json",derivatives);
  ck("derivative_prior_stages_unchanged",same(row.stages.slice(0,-1),JSON.parse(old["metadata/program_source_derivations.json"].raw).programs.find(x=>x.path==="run_first_compile.py").stages),{retained_stage_count:row.stages.length-1});
  const dispatch=JSON.parse(old["metadata/named_dispatch_fields.json"].raw);
  for(const r of dispatch.bindings)if(r.path==="plan.json"||r.path==="run_first_compile.py")r.identity=files[r.path].pin;
  put("metadata/named_dispatch_fields.json",dispatch);
  const activation=JSON.parse(old["activation_dispatch_contract.json"].raw);
  for(const r of activation.bindings)if(r.path==="plan.json"||r.path==="run_first_compile.py")r.identity=files[r.path].pin;
  put("activation_dispatch_contract.json",activation);
  const runtime=JSON.parse(old["metadata/runtime_review_consumer_requirements.json"].raw);
  runtime.coordinator=desc("run_first_compile.py");
  put("metadata/runtime_review_consumer_requirements.json",runtime);
  for(const p of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){
    const d=JSON.parse(files[p].raw);
    for(const target of ["plan.json","run_first_compile.py"]){
      const r=d.bindings.find(x=>x.path===target);
      ck(p+":"+target,same(r.identity,files[target].pin),{bound:r.identity});
    }
  }
  ck("runtime_coordinator_descriptor",same(runtime.coordinator,desc("run_first_compile.py")),{pin:files["run_first_compile.py"].pin});
  ck("reviewed_commit_literal_preserved",runtime.literal_fields.includes("reviewed_commit")&&files["run_first_compile.py"].raw.includes("review['reviewed_commit']"),{literal_fields:runtime.literal_fields.length});
  for(const p of ["owned_decoder/decode_owned_original.js","print_retained_diagnostics.py","owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json","requirements.json","checkout_payload_index.json","compile_source/harness/import_inventory.json","expected_official_protection_shape.json","accepted_imports.json","workflow.yml.draft","prepared_source/Batch31SymbolEightParityDFA0001.lean"]){
    ck("unchanged:"+p,files[p]===old[p],{pin:old[p].pin});
  }
  const delta={schema:"p196.canonical_DFA12184.C01.narrow_metadata_correction.v1",status:"CORRECTED_SOURCE_ONLY_REVIEW_PENDING",before_publication:F.data.subject,finding:{path:history+"/finding.json",...F.pin},plan:{before:old["plan.json"].pin,after:files["plan.json"].pin,changes:F.data.facts,inverse_exact:true},coordinator:stage,source_unchanged:F.data.subject.source,decoder_unchanged:dec,producer_unchanged:prod,unchanged_scope:{accepted_imports:16,total_closure:17,restoration_destinations:44,distinct_payloads:44,compile_protections:45,official_protections:67,endpoints:6,compile_seconds:120,kernel_seconds:120,audit_seconds:60},historical_control_checks:{main:F.data.subject.commit,main_binding_pass:406,main_outer_pass:260,inert_preparation_pass:167,not_replayed:true,coverage_limitation:"Those passed checks did not compare the four nested descriptors; C01 and the exact original bytes remain preserved.",historical_prospective_binding_record:"metadata/prospective_dependency_binding_delta.json",historical_current_check_rows:"validation/current_binding_checks.json"},actual_failure_claimed:false,source_changes:0,program_logic_changes:0,subject_calls:0,ref_calls:0,activation_owner:"Root"};
  put(meta+"/correction.json",delta);
  const result={schema:"p196.canonical_DFA12184.C01.narrow_author_checks.v1",status:checks.some(x=>x.status==="FAIL")?"FAIL":"PASS",checks,pass:checks.filter(x=>x.status==="PASS").length,fail:checks.filter(x=>x.status==="FAIL").length,accepted_prior_comparisons_replayed:0,subject_calls:0};
  put(meta+"/checks.json",result);
  put(meta+"/summary.json",{schema:"p196.canonical_DFA12184.C01.author_summary.v1",status:result.status,correction:desc(meta+"/correction.json"),checks:desc(meta+"/checks.json"),new_comparisons:result.pass,failed_current:result.fail,retained_prior_main_binding:406,retained_prior_outer:260,retained_preparation:167,previous_checks_replayed:0,subject_calls:0,independent_review_pending:true});
  files[meta+"/construct_correction.js"]={raw:constructionPin.raw,pin:constructionPin.pin};
  const manifest=JSON.parse(old["source_manifest.json"].raw);
  manifest.current_checks=desc(meta+"/summary.json");
  manifest.program_derivations=desc("metadata/program_source_derivations.json");
  manifest.narrow_correction=desc(meta+"/correction.json");
  manifest.previous_manifest={commit:F.data.subject.commit,path:history+"/before/source_manifest.json",...old["source_manifest.json"].pin};
  manifest.files=Object.keys(files).filter(p=>!manifest.excluded_self_and_outer_requests.includes(p)).sort().map(p=>desc(p));
  manifest.file_count=manifest.files.length;
  put("source_manifest.json",manifest);
  const ops=JSON.parse(old["review_request.json"].raw), decoder=JSON.parse(old["owned_decoder/review_request.json"].raw);
  for(const q of [ops,decoder]){
    q.source_manifest=desc("source_manifest.json"); q.plan=desc("plan.json"); q.coordinator=desc("run_first_compile.py");
    q.author_checks=desc(meta+"/summary.json");
    q.narrow_correction=desc(meta+"/correction.json");
    q.required_review_fields.plan_sha256=files["plan.json"].pin.sha256;
    q.required_review_fields.source_manifest_sha256=files["source_manifest.json"].pin.sha256;
  }
  ops.required_review_fields.coordinator_sha256=files["run_first_compile.py"].pin.sha256;
  ops.required_runtime_review_fields=desc("metadata/runtime_review_consumer_requirements.json");
  ops.exact_derivations=desc("metadata/program_source_derivations.json");
  ops.author_successful_comparisons=result.pass;
  ops.retained_prior_main_binding_comparisons=406;
  ops.retained_prior_outer_comparisons=260;
  decoder.current_derivations=desc("metadata/program_source_derivations.json");
  put("review_request.json",ops);put("owned_decoder/review_request.json",decoder);
  const changed=Object.keys(old).filter(p=>files[p].pin.git_blob!==old[p].pin.git_blob);
  const added=Object.keys(files).filter(p=>!old[p]);
  return {files,plan:after,operations_request:ops,decoder_request:decoder,manifest,checks:result,delta,changed,added,expected_changed:changedExpected,source:F.data.subject.source,original:F.data.subject};
}