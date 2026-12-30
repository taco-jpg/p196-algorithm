function reviewRepair(d,H){
  const checks=[]; const add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fp=(r)=>H.fingerprint(r);
  const declarations=(raw)=>{const ms=Array.from(raw.matchAll(/^(private )?(theorem|def|lemma|abbrev|structure|inductive)\s+([A-Za-z0-9_]+)/gm));return Object.fromEntries(ms.map((m,i)=>[m[3],{private:!!m[1],kind:m[2],text:raw.slice(m.index,i+1<ms.length?ms[i+1].index:raw.length).trimEnd()}]));};
  for(const k of ["original","repaired","audit","delta","prior_review","failure","receipt","log"]){add("whole_pin_"+k,same(fp(d[k].raw),d[k].pin),d[k].pin);}
  const delta=JSON.parse(d.delta.raw),f=JSON.parse(d.failure.raw),receipt=JSON.parse(d.receipt.raw);
  add("delta_original",same(delta.original,d.original.pin)); add("delta_repaired",same(delta.repaired,d.repaired.pin)); add("delta_audit",same(delta.unchanged_audit,d.audit.pin));
  let forward=d.original.raw;for(const [i,e]of delta.edits.entries()){add("forward_unique_"+i,forward.split(e.before).length-1===1);forward=forward.replace(e.before,e.after);}
  add("whole_forward",forward===d.repaired.raw);
  let reverse=d.repaired.raw;for(const [i,e]of [...delta.edits].reverse().entries()){add("inverse_unique_"+i,reverse.split(e.after).length-1===1);reverse=reverse.replace(e.after,e.before);}
  add("whole_inverse",reverse===d.original.raw);
  add("exact_two_edit_groups",delta.edits.length===2);
  const old=declarations(d.original.raw),cur=declarations(d.repaired.raw),changed=Object.keys(old).filter(k=>old[k].text!==cur[k]?.text),added=Object.keys(cur).filter(k=>!old[k]);
  const declarationObservations=[];
  for(const k of Object.keys(old)){
    const isChanged=d.scope==="263repair01"&&["zero_q_filter","one_q_filter"].includes(k);
    const pass=isChanged?old[k].text.split(":= by")[0]===cur[k]?.text.split(":= by")[0]:old[k].text===cur[k]?.text;
    declarationObservations.push({name:k,comparison:isChanged?"unchanged_complete_proposition":"unchanged_whole_declaration",pass,original:fp(old[k].text),current:fp(cur[k]?.text||"")});
    add("declaration_"+k,pass);
  }
  const lineSelect=(s,re)=>s.split("\n").filter(x=>re.test(x));
  add("imports_unchanged",same(lineSelect(d.original.raw,/^import /),lineSelect(d.repaired.raw,/^import /)));
  add("opens_unchanged",same(lineSelect(d.original.raw,/^open /),lineSelect(d.repaired.raw,/^open /)));
  add("options_unchanged",same(lineSelect(d.original.raw,/^set_option /),lineSelect(d.repaired.raw,/^set_option /)));
  add("namespace_unchanged",same(lineSelect(d.original.raw,/^namespace /),lineSelect(d.repaired.raw,/^namespace /)));
  add("source_queries_unchanged",same(lineSelect(d.original.raw,/^#(?:check|print axioms) /),lineSelect(d.repaired.raw,/^#(?:check|print axioms) /)));
  const expectedQueries=d.scope==="262repair01"?2:4;
  add("source_query_count",lineSelect(d.repaired.raw,/^#(?:check|print axioms) /).length===expectedQueries);
  add("literal_query_count",lineSelect(d.audit.raw,/^#(?:check|print axioms) /).length===expectedQueries);
  add("no_new_forbidden_source",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(d.repaired.raw));
  add("actual_failure_original_source",same(f.source,d.original.pin));
  add("actual_failure_full_audit",same(f.audit,d.audit.pin));
  add("actual_failure_complete_receipt_pin",same(f.receipt,d.receipt.pin));
  add("actual_failure_complete_raw_log_pin",same(f.failed_source_log,d.log.pin));
  add("actual_run_head_join",receipt.github.GITHUB_RUN_ID===String(f.run)&&receipt.github.GITHUB_SHA===f.head);
  const leaves=receipt.stages.filter(s=>s.role==="leaf");
  add("one_failed_source_leaf_only",leaves.length===1&&leaves[0].kind==="compile"&&leaves[0].returncode===1&&leaves[0].status==="FAILED_ACTUAL_STAGE");
  add("raw_log_matches_original_leaf",leaves[0].log.bytes===d.log.pin.bytes&&leaves[0].log.sha256===d.log.pin.sha256);
  add("original_zero_admission",receipt.accepted_modules.length===0&&receipt.canonical_pool_admission===false&&receipt.generated_objects_preserved.length===0);
  add("original_no_provider_execution",receipt.accepted_provider_replays_started===0&&receipt.accepted_provider_stage_reruns_started===0&&receipt.accepted_source_recompilations_started===0);
  add("original_final_integrity",receipt.runtime_inputs_unchanged===true&&receipt.final_input_integrity_errors.length===0);
  add("whole_cost_matches_original",receipt.current_runner_charge_seconds===f.whole_runner_charge_seconds);
  add("strict_warning_and_autoimplicit_flags",leaves[0].command.includes("-DwarningAsError=true")&&leaves[0].command.includes("-DautoImplicit=false"));
  const errorHeaders=lineSelect(d.log.raw,/\.lean:\d+:\d+: error:/);
  let arithmeticRows=[];
  if(d.scope==="262repair01"){
    add("sixteen_old_declarations_unchanged",Object.keys(old).length===16&&changed.length===0);
    add("only_exact_private_helper_added",same(added,["head_ten_next_three_low_zero"])&&cur.head_ten_next_three_low_zero.private);
    add("accepted228_whole_pin",same(fp(d.accepted228.raw),d.accepted228.pin));
    const supplier=declarations(d.accepted228.raw),helper="head_ten_next_three_low_zero";
    add("accepted_helper_is_private",supplier[helper].private===true);
    add("exact_whole_helper_copy",cur[helper].text===supplier[helper].text);
    add("exact_declared_helper_fingerprint",same(fp(cur[helper].text+"\n"),delta.helper_origin.helper));
    add("local_row_bit_copy_exact",cur.row_bit.text===supplier.row_bit.text);
    add("local_row_ng_copy_exact",cur.row_ng.text===supplier.row_ng.text);
    add("common_open_environment",lineSelect(d.accepted228.raw,/^open /).every(x=>lineSelect(d.repaired.raw,/^open /).includes(x)));
    add("existing_public_outer_symbol_already_used",d.original.raw.includes("have emitted := next_column_overflow_outer P W hP.1 grow"));
    add("same_actual_helper_application",d.repaired.raw.includes("have headLow := head_ten_next_three_low_zero P U W L\n    hP hU hT hLW hGrowP hPU hP0 hcU hcT"));
    add("corrected_private_visibility_comment",d.repaired.raw.includes("The accepted228 head helper is private")&&!d.repaired.raw.includes("The accepted228 head-low-zero theorem is reused, not reproved."));
    add("original_two_error_headers_preserved",errorHeaders.length===2&&errorHeaders.some(x=>x.includes("unknown identifier 'head_ten_next_three_low_zero'"))&&errorHeaders.some(x=>x.includes("unsolved goals")));
    add("original_sorryAx_is_rejected_history",d.log.raw.includes("sorryAx")&&f.failed_axiom_output.includes("rejected"));
  }else{
    add("thirty_eight_headers_unchanged",Object.keys(old).length===38&&Object.keys(cur).length===38);
    add("only_two_private_bodies_changed",same(changed,["zero_q_filter","one_q_filter"])&&added.length===0);
    for(const [name,lo,hi,allowed]of [["zero_q_filter",4,11,[4,5,8,9]],["one_q_filter",12,18,[12,13,14,17,18]]]){
      const t=cur[name].text,line=t.split("\n").find(x=>x.includes("have qCases"));
      const values=Array.from(line.matchAll(/\bq=(\d+)/g),m=>Number(m[1]));
      add(name+"_finite_cover",same(values,Array.from({length:hi-lo+1},(_,i)=>i+lo)));
      add(name+"_rfl_branches",t.split("\n").find(x=>x.includes("rcases qCases")).match(/\brfl\b/g).length===hi-lo+1&&t.endsWith("<;> omega"));
      add(name+"_private",cur[name].private);
      for(let q=lo;q<=hi;q++)for(let dBit=0;dBit<=1;dBit++){const b=(q+1)%10+Math.floor((q+dBit)/10),residue=b%5,premise=[0,1,4].includes(residue),conclusion=allowed.includes(q);arithmeticRows.push({lemma:name,q,d:dBit,b,residue,premise,conclusion,implication:!premise||conclusion});}
    }
    add("thirty_closed_scalar_rows",arithmeticRows.length===30&&arithmeticRows.every(x=>x.implication));
    add("original_six_errors_two_locations",errorHeaders.length===6&&new Set(errorHeaders.map(x=>x.split(": error:")[0])).size===2&&errorHeaders.every(x=>/\.lean:(181|188):44: error: omega/.test(x)));
    add("original_sorryAx_is_rejected_history",d.log.raw.includes("sorryAx")&&f.failed_axiom_output.includes("rejected"));
  }
  return{schema:"p196-current-source-repair-independent-comparisons-v1",scope:d.scope,count:checks.length,failed:checks.filter(x=>!x.pass),checks,declaration_observations:declarationObservations,old_declaration_count:Object.keys(old).length,current_declaration_count:Object.keys(cur).length,changed_old_declarations:changed,added_declarations:added,raw_original_error_headers:errorHeaders,closed_scalar_rows:arithmeticRows,scalar_qualification:"Focused current arithmetic implications only; no complete trajectory, native elaboration or historical proof execution is inferred.",native:0,provider:0,source_suite:0,historical_suite:0};
}
