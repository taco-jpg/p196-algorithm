function checkCurrentSourceApiControl(docs, api, initialChecks, inverse, H) {
 const checks=initialChecks.slice(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function add(id,pass,evidence={}){checks.push({id,pass:!!pass,evidence});}
 const byPin=new Map(Object.values(docs).map(d=>[d.pin.git_blob,d]));
 const program=docs["PROGRAM.js"],driver=docs["DRIVER.js"],old=docs["history/INITIAL_DRIVER.js"];
 let f=old.text;
 for(let i=0;i<inverse.operations.length;i++){const op=inverse.operations[i];add("driver_forward_unique:"+i,f.split(op.before).length===2);f=f.replace(op.before,op.after);}
 let b=driver.text;
 for(let i=inverse.operations.length-1;i>=0;i--){const op=inverse.operations[i];add("driver_reverse_unique:"+i,b.split(op.after).length===2);b=b.replace(op.after,op.before);}
 add("driver_whole_forward",f===driver.text,{old:old.pin,current:driver.pin});
 add("driver_whole_inverse",b===old.text,{old:old.pin,current:driver.pin});
 add("subject_program_unchanged",eq(program.pin,inverse.program_unchanged),{current:program.pin});
 add("subject_input_unchanged",eq(docs["INPUT.json"].pin,inverse.input_unchanged),{current:docs["INPUT.json"].pin});
 add("subject_boundary_unchanged",eq(docs["BOUNDARY.json"].pin,inverse.boundary_unchanged),{current:docs["BOUNDARY.json"].pin});
 for(const r of api.own.concat(api.called)){
   const d=byPin.get(r.source.git_blob);if(!d)throw Error("missing source "+r.qualified_name);
   add("lean_reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full,{source:r.source,span:r.span});
   add("lean_full_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
   add("lean_type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
   add("lean_body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
   add("lean_source_interval:"+r.qualified_name,eq(H.utf8(d.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)));
 }
 for(const r of api.query_and_control){
   const d=byPin.get(r.source.git_blob);
   add("js_source_interval:"+r.name,!!d&&eq(H.utf8(d.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)),{source:r.source,span:r.span});
   add("js_block_pin:"+r.name,eq(H.pin(r.full),r.full_pin));
 }
 const actual=docs["source/P196/W20ScalarT240/Terminal22Selected16Forced24HeadsThrough36Consumer.lean.txt"].text;
 const defs=docs["source/P196/W20ScalarT240/Terminal22Selected16Forced24HeadsThrough36Defs.lean.txt"].text;
 add("four_complete_own_declarations",api.own.length===4,{names:api.own.map(r=>r.qualified_name)});
 add("two_new_print_endpoints",(defs+actual).match(/^#print axioms /gm).length===2,{prints:api.new_lean_prints});
 add("no_new_axiom_sorry_native_decide",!/\b(?:axiom|sorry|native_decide|admit)\b/.test((defs+actual).replace(/^#print axioms .*/gm,"")),{new_sources:api.own.map(r=>r.source.git_blob)});
 add("certificate_retains_both_bits_and_full_edge_guard",defs.includes("forestStepClaim s (forestMembers (forest s)) (forest (s+1)) (oneGuard (s+1))"),{certificate:api.own.find(r=>r.name==="Certificate").full_pin});
 add("conditional_entry_not_implicit_instance",actual.includes("(cert : Certificate)")&&actual.includes("(hentry : (rows.getD (b+25) []).take 12∈seedRows)")&&actual.includes("cert.seed_cover _ hentry"));
 add("same_caps_base_width_and_guard_assumptions",actual.includes("(hc : capsB width rows=true)")&&actual.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&actual.includes("(hw15 : 15≤width)")&&actual.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&actual.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"));
 const calls=[...actual.matchAll(/caps_forest_forward_mem width rows hc b hb\n      (\d+) \(by decide\) (\d+) \(by decide\) \(by omega\)/g)];
 add("eleven_actual_forward_calls",calls.length===11,{stages:calls.map(m=>[Number(m[1]),Number(m[2])])});
 for(let i=0;i<calls.length;i++){
  const phase=25+i,k=[12,12,12,12,11,11,11,11,10,10,10][i],next=phase+1;
  add("actual_call_same_stage:"+phase,Number(calls[i][1])===phase&&Number(calls[i][2])===k);
  add("actual_source_step_and_guard:"+phase,actual.includes("at"+phase+" hg"+next+" (cert.steps "+phase+" (by decide) (by decide))")&&actual.includes("guards "+next+" (by decide) (by decide)"));
 }
 add("physical_import_shorter_support_exact",actual.includes("import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport\n"));
 const dt=driver.text;
 const ordered=["check(!load(\"cp210_query_execution_latch\")","store(\"cp210_query_execution_latch\",{stage:\"CONSUMING\"","github_create_blob","\"consumption remote retention\"","stage:\"CONSUMED_INVOKING\"","produced=fn("];
 let prior=-1;for(const token of ordered){const at=dt.indexOf(token);add("driver_order:"+token,at>prior,{offset:at});prior=at;}
 add("driver_exact_released_identity",dt.includes('check(same(H.pin(load("cp210_query_driver").text),release.value.driver),"exact released driver");'));
 add("driver_input_program_cache_hashes",dt.includes('same(H.pin(input.text),boundary.value.input)&&same(H.pin(program.text),boundary.value.program)')&&dt.includes('same(H.pin(cache.text),boundary.value.cache.result)'));
 add("driver_entire_cache_equality",dt.includes('JSON.stringify(JSON.parse(input.text).old_cache)===JSON.stringify(JSON.parse(cache.text))'));
 add("driver_single_query_call",(dt.match(/produced=fn\(/g)||[]).length===1);
 add("driver_no_retry",!/\b(?:while|for)\s*\(/.test(dt)&&dt.includes("retry_allowed:false"));
 const retention=["produced=fn(","store(\"cp210_original_result_value\",produced)","serialized=JSON.stringify(produced)","store(\"cp210_original_result_text\",serialized)","resultPin=H.pin(serialized)","store(\"cp210_original_result\",","const finalizedElapsed=Date.now()-started"];
 prior=-1;for(const token of retention){const at=dt.indexOf(token);add("driver_retention_order:"+token,at>prior,{offset:at});prior=at;}
 add("driver_final_elapsed_controls_status",dt.includes("const withinBound=finalizedElapsed<=boundary.value.limits.wall_ms;")&&dt.includes('const status=withinBound?produced.status:"FINALIZATION_WALL_LIMIT_UNADOPTED";'));
 add("driver_final_elapsed_controls_adoption",dt.includes('adoptable:withinBound&&produced.status==="COMPLETE"')&&dt.includes("adoptable:execution.adoptable"));
 add("driver_raw_status_preserved",dt.includes("raw_status:produced.status")&&dt.includes("result:resultPin"));
 add("driver_failure_has_all_available_stages",dt.includes('status:"FAILED_CONSUMED_UNADOPTED"')&&dt.includes("produced_value:produced!==null")&&dt.includes("serialized_text:serialized!==null")&&dt.includes("result_pin:resultPin")&&dt.includes('store("cp210_failure_receipt_value",failure)')&&dt.includes('store("cp210_failure_receipt_text",ft)'));
 add("driver_failure_hash_failure_retained",dt.includes('catch(pinError) { store("cp210_failure_receipt_pin_error",String(pinError)); }'));
 add("driver_evaluator_parse_before_invocation_flag",dt.indexOf('const fn=eval("("')<dt.indexOf("invoked=true;")&&dt.indexOf("invoked=true;")<dt.indexOf("produced=fn("));
 add("driver_no_publication_or_native_endpoint_scope",!/\b(?:exec_command|subprocess|child_process|write_stdin|update_ref|create_ref|dispatch_workflow|native_decide)\b/.test(dt));
 return checks;
}
