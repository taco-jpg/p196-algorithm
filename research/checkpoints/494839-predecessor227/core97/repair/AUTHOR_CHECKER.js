function checkRepair(oldSource,currentSource,consumer,forward,api,inverse,stdout,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const sources=Object.fromEntries([oldSource,currentSource,consumer,forward].map(s=>[s.pin.git_blob,s]));
 for(const r of [...api.old_own,...api.current_own,...api.unchanged_caller,...api.called]){
  const source=sources[r.source.git_blob],p=source.text.indexOf(r.full);
  ck(r.source.git_blob+":"+r.name+":pin",pinEq(source.pin,r.source));
  ck(r.source.git_blob+":"+r.name+":full",p===r.span.char_start&&source.text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck(r.source.git_blob+":"+r.name+":decomposition",r.type+r.separator+r.body===r.full);
  ck(r.source.git_blob+":"+r.name+":bytes",H.utf8(source.text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(source.text.slice(0,r.span.char_end)).length===r.span.byte_end);
  for(const k of ["full","type","body"])ck(r.source.git_blob+":"+r.name+":"+k,pinEq(H.pin(r[k]),r[k+"_pin"]));
 }
 const op=inverse.operations[0];
 ck("one_exact_replacement",inverse.operations.length===1&&oldSource.text.split(op.before).length===2&&currentSource.text.split(op.after).length===2);
 ck("whole_forward",oldSource.text.replace(op.before,op.after)===currentSource.text);
 ck("whole_reverse",currentSource.text.replace(op.after,op.before)===oldSource.text);
 ck("before_offset",oldSource.text.indexOf(op.before)===op.char_start&&H.utf8(oldSource.text.slice(0,op.char_start)).length===op.byte_start);
 ck("after_offset",currentSource.text.indexOf(op.after)===op.char_start);
 ck("whole_prefix_unchanged",oldSource.text.slice(0,op.char_start)===currentSource.text.slice(0,op.char_start));
 ck("whole_suffix_unchanged",oldSource.text.slice(op.old_char_end)===currentSource.text.slice(op.new_char_end));
 for(let i=0;i<api.current_own.length;i++){
  const a=api.old_own[i],b=api.current_own[i];
  ck("public_identity:"+a.name,a.name===b.name&&a.kind===b.kind&&a.visibility===b.visibility&&a.qualified_name===b.qualified_name);
  ck("exact_type:"+a.name,a.type===b.type&&pinEq(a.type_pin,b.type_pin));
  if(a.name!=="caps_window57_mem")ck("exact_full_declaration:"+a.name,a.full===b.full);
 }
 ck("declarations7_unchanged",api.old_own.length===7&&api.current_own.length===7);
 const collect=(s,re)=>[...s.matchAll(re)].map(x=>x[0]);
 ck("imports_exact",eq(collect(oldSource.text,/^import .+$/gm),collect(currentSource.text,/^import .+$/gm)));
 ck("options_exact",eq(collect(oldSource.text,/^set_option .+$/gm),collect(currentSource.text,/^set_option .+$/gm)));
 ck("prints_exact",eq(collect(oldSource.text,/^#print axioms .+$/gm),collect(currentSource.text,/^#print axioms .+$/gm)));
 ck("heartbeat8M_unchanged",currentSource.text.includes("set_option maxHeartbeats 8000000"));
 ck("two_prints",collect(currentSource.text,/^#print axioms .+$/gm).length===2);
 ck("consumer_whole_unchanged",pinEq(H.pin(consumer.text),inverse.unchanged_consumer));
 ck("only_existing_forward_api",api.called.length===1&&api.called[0].name==="partial_edge_forward"&&api.called[0].type.includes("dst = (partialRaw s src c).drop (advance s)"));
 for(let phase=53;phase<=56;phase++){
  const line="have hq"+(phase+1)+" : rawNext "+phase+" q"+phase+" c"+phase+".val = q"+(phase+1)+" := hf"+phase+".2.symm";
  ck("typed_actual_equality:"+phase,op.after.includes(line));
  ck("same_fin_definition:"+phase,oldSource.text.includes("let c"+phase+" : Fin 2 := ⟨highCarry (b+"+phase+") (rows.getD (b+"+phase+") []) 5,"));
 }
 ck("conjunction_rewrite_folded",op.after.includes("simp only [windowAllowed, hq54, hq55, hq56, hq57,"));
 ck("target_rewrite_folded",op.after.includes("simpa only [windowTarget, hq54, hq55, hq56, hq57] using hm"));
 ck("original_eleven_facts_exact",op.after.includes("exact ⟨hs, he53, hg54, he54, hg55, hh55, he55, hg56, hh56, he56, hg57⟩"));
 ck("same_window_member_application",op.after.includes("window_members srcs dst hstep q53 hentry c53 c54 c55 c56 ha"));
 ck("no_rawNext_or_physical_simp_unfold",!/\[(?:[^\]\n]*, )?(?:rawNext|partialRaw|partialEdgeB|highCarry|norm)(?:,|\])/.test(op.after));
 ck("no_holes",!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b/m.test(currentSource.text));
 ck("observed_mismatch",stdout.text.includes("124:15: error: application type mismatch")&&stdout.text.includes("And.intro he53"));
 ck("observed_timeout_both",stdout.text.includes("124:69: error: (deterministic) timeout")&&stdout.text.includes("126:2: error: (deterministic) timeout"));
 ck("rejected_original_axiom",stdout.text.includes("caps_window57_mem' depends on axioms: [propext, sorryAx, Quot.sound]"));
 return {schema:"p196-remaining97-defs-proof-repair-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_PENDING_INDEPENDENT_PEER_AND_NATIVE":"BLOCKED",old_source:oldSource.pin,current_source:currentSource.pin,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,physical_predicate_calls:0,source_invocations:0,scope:"Exact one-proof-tail edit, full old/current type/body bindings, original retained diagnostics only."};
}
