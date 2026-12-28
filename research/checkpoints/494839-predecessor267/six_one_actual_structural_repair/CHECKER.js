function reviewActualProfileRepair(i,H) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("before_pin",eq(H.pin(i.before.text),i.before.pin));
 ck("after_pin",eq(H.pin(i.after.text),i.after.pin));
 ck("whole_inverse_before",i.inverse.before_source===i.before.text);
 ck("whole_inverse_after",i.inverse.after_source===i.after.text);
 const op=i.inverse.operations[0];
 ck("one_edit",i.inverse.operations.length===1);
 ck("whole_forward",i.before.text.slice(0,op.char_offset)+op.after+i.before.text.slice(op.char_offset+op.before.length)===i.after.text);
 ck("whole_reverse",i.after.text.slice(0,op.char_offset)+op.before+i.after.text.slice(op.char_offset+op.after.length)===i.before.text);
 ck("exact_before_region",i.before.text.slice(op.char_offset,op.char_offset+op.before.length)===op.before);
 ck("utf8_offset",H.utf8(i.before.text.slice(0,op.char_offset)).length===op.byte_offset);
 ck("twenty_two_actual_blocks",i.old.length===22&&i.api.own.length===22);
 for(const o of i.old){const n=i.api.own.find(r=>r.name===o.name);
   ck("retained:"+o.name,!!n);if(!n)continue;
   ck("type_exact:"+o.name,o.type===n.type);
   ck("visibility_exact:"+o.name,o.visibility===n.visibility);
   ck("separator_exact:"+o.name,o.separator===n.separator);
   ck((o.name==="six_last_data"?"one_changed_body:":"complete_exact:")+o.name,o.name==="six_last_data"?o.body!==n.body:o.full===n.full);
 }
 const r=i.api.own.find(r=>r.name==="six_last_data");
 ck("structural_branch_repair",!/\bomega\b/.test(r.body)&&r.body.includes("cases four.1")&&r.body.includes("cases zero.1")&&r.body.includes("cases five.1")&&r.body.includes("Or.inl")&&r.body.includes("Or.inr"));
 const controls=t=>t.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l));
 ck("imports_options_three_audits_exact",eq(controls(i.before.text),controls(i.after.text))&&i.api.prints.length===3);
 ck("no_unchecked_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(i.after.text));
 const whole=new Map(i.api.whole_sources.map(w=>[w.module,w]));
 for(const w of whole.values())ck("whole_pin:"+w.module,eq(H.pin(w.source_text),w.pin));
 for(const row of [...i.api.own,...i.api.called]){
  const w=whole.get(row.module),s=row.span,n=row.module+"."+row.name;
  ck("source:"+n,eq(row.source,w.pin)&&row.source_file===w.path);
  ck("span:"+n,w.source_text.slice(s.char_start,s.char_end)===row.full);
  ck("utf8:"+n,H.utf8(w.source_text.slice(0,s.char_start)).length===s.byte_start&&H.utf8(w.source_text.slice(0,s.char_end)).length===s.byte_end);
  ck("decomposition:"+n,row.type+row.separator+row.body===row.full);
  for(const k of ["type","body","full"])ck(k+"_pin:"+n,eq(H.pin(row[k]),row[k+"_pin"]));
 }
 for(const row of i.api.called){
  const old=[...i.prior.own,...i.prior.called].find(r=>r.module===row.module&&r.name===row.name);
  ck("unchanged_called:"+row.module+"."+row.name,!!old&&old.full===row.full&&old.type===row.type&&old.body===row.body);
 }
 ck("api_counts",eq(i.api.counts,{own:22,called:27,whole_sources:12,prints:3}));
 ck("observed_source_exact",eq(i.result.source,i.before.pin));
 ck("observed_failure",i.result.returncode===1&&i.result.object===null&&!i.result.adoptable_object&&i.result.compiler_invocations===1);
 ck("observed_stdout_pin",eq(H.pin(i.stdout),i.result.stdout));
 ck("two_observed_constraints_diagnostics",(i.stdout.match(/No usable constraints found/g)||[]).length===2);
 ck("three_rejected_audits",(i.stdout.match(/sorryAx/g)||[]).length===3);
 ck("failed_line_is_only_target",i.before.text.split("\n")[137].includes("rcases hk with rfl | rfl"));
 ck("same_limits",i.result.limits.wall_seconds_per_source===1200&&i.result.limits.address_space_bytes===6442450944&&i.result.limits.threads===1);
 ck("exact_82_plus_one",i.baseImports.installed.length===82&&i.imports.installed.length===83&&eq(i.imports.installed.slice(0,82),i.baseImports.installed));
 ck("accepted_algebra_row_exact",eq(i.imports.installed[82],i.accepted[0]));
 ck("accepted_algebra_source",eq(i.accepted[0].source,whole.get("P196.W20ScalarT240.Terminal5SixOneSixFifthAlgebra").pin));
 ck("accepted_raw_identity",i.accepted[0].object.git_blob==="c82c168f4fd56f2f99ed85a8c63314f8eb13b435"&&i.accepted[0].read_only===true);
 return {schema:"six-one-actual-repair-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_native_invocation:true,no_query_or_predicate_replay:true};
}
