function checkRootEightPacket(bundle,H){
 const checks=[];function ck(id,ok,detail){checks.push({id,pass:!!ok,detail});}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=bundle.api,src=new Map(A.whole_sources.map(s=>[s.module,s]));
 const all=[...A.own,...A.called],records=new Map(all.map(r=>[r.qualified_name,r]));
 ck("counts.own",A.own.length===21);
 ck("counts.called",A.called.length===141);
 ck("counts.whole",A.whole_sources.length===31);
 ck("counts.prints",A.prints.length===17);
 ck("counts.owned_modules",new Set(A.own.map(r=>r.module)).size===8);
 for(const s of A.whole_sources){
  ck("source.pin."+s.module,same(H.pin(s.source_text),s.pin));
  ck("source.path."+s.module,s.path.endsWith(s.module.replaceAll(".","/")+".lean.txt"));
  ck("source.role."+s.module,typeof s.role==="string"&&s.role.length>0);
 }
 for(const r of all){
  const s=src.get(r.module),id=r.module+"."+r.name;
  ck("declaration.source."+id,!!s&&s.pin.git_blob===r.source.git_blob);
  ck("declaration.path."+id,!!s&&s.path===r.source_file);
  ck("declaration.reconstruction."+id,r.type+r.separator+r.body===r.full);
  ck("declaration.full_pin."+id,same(H.pin(r.full),r.full_pin));
  ck("declaration.type_pin."+id,same(H.pin(r.type),r.type_pin));
  ck("declaration.body_pin."+id,same(H.pin(r.body),r.body_pin));
  const bs=r.span.byte_start??r.span.start_byte,be=r.span.byte_end??r.span.end_byte;
  ck("declaration.byte_span."+id,!!s&&same(Array.from(H.utf8(s.source_text)).slice(bs,be),Array.from(H.utf8(r.full))));
  ck("declaration.proof_separator."+id,r.kind!=="theorem"||r.separator===":="&&r.body.trimStart().startsWith("by"));
 }
 for(const s of A.whole_sources.filter(s=>s.role==="SUBJECT")){
  ck("subject.clean."+s.module,!/\b(sorry|admit|native_decide|unsafe|axiom|by_contra)\b/.test(s.source_text.replace(/^#print axioms.*$/gm,"")));
  ck("subject.settings."+s.module,s.source_text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000"));
  const prints=[...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("subject.prints."+s.module,same(prints,A.prints.filter(p=>p.module===s.module).map(p=>p.selector)));
 }
 for(const p of A.prints)ck("print.owned."+p.qualified_name,A.own.some(r=>r.module===p.module&&r.qualified_name===p.qualified_name));
 for(const d of bundle.deltas.sources){
  let f=d.old_full,r=d.current_full;
  for(const op of d.operations){ck("delta.old_once."+op.declaration,f.split(op.old_text).length===2);ck("delta.new_once."+op.declaration,r.split(op.new_text).length===2);f=f.replace(op.old_text,op.new_text);r=r.replace(op.new_text,op.old_text);}
  ck("delta.forward."+d.module,f===d.current_full);
  ck("delta.reverse."+d.module,r===d.old_full);
  ck("delta.old_pin."+d.module,same(H.pin(d.old_full),d.old));
  ck("delta.current_pin."+d.module,same(H.pin(d.current_full),d.current));
  ck("delta.imports."+d.module,same(d.imports_old,d.imports_current));
  ck("delta.prints."+d.module,same(d.prints_old,d.prints_current));
  ck("delta.one_body."+d.module,d.operations.length===1);
  for(const q of d.declarations)ck("delta.type."+d.module+"."+q.name,q.type_unchanged);
 }
 let passed=0,clean=0;
 for(const n of bundle.native.records){
  const v=n.receipt.value,fs=new Map(n.files.map(f=>[f.file,f]));
  ck("native.receipt_pin."+n.name,same(H.pin(n.receipt.text),n.receipt.pin));
  ck("native.receipt_parse."+n.name,same(JSON.parse(n.receipt.text),v));
  ck("native.original_count."+n.name,v.original_invocations===1);
  ck("native.limits."+n.name,v.timeout_seconds===1200&&v.address_space_bytes===6442450944);
  for(const f of n.files)ck("native.file_pin."+n.name+"."+f.file,same(H.pin(f.text),f.pin));
  ck("native.source_pin."+n.name,fs.get("SOURCE.lean.txt").pin.git_blob===v.source_git_blob&&fs.get("SOURCE.lean.txt").pin.sha256===v.source_sha256&&fs.get("SOURCE.lean.txt").pin.bytes===v.source_bytes);
  ck("native.stdout_pin."+n.name,fs.get("STDOUT.txt").pin.sha256===v.stdout_sha256);
  ck("native.stderr_pin."+n.name,fs.get("STDERR.txt").pin.sha256===v.stderr_sha256);
  const aud=[...fs.get("STDOUT.txt").text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  ck("native.audit_count."+n.name,aud.length===v.axiom_prints);
  if(v.status==="PASS"){
   passed++;clean+=aud.length;
   ck("native.exit."+n.name,v.exit_code===0&&v.object_bytes>0&&typeof v.object_sha256==="string");
   ck("native.current."+n.name,src.get(v.module)?.pin.git_blob===v.source_git_blob);
   ck("native.no_error."+n.name,!/\berror:|sorryAx|PANIC/.test(fs.get("STDOUT.txt").text)&&fs.get("STDERR.txt").text==="");
   ck("native.exact_selectors."+n.name,same(aud.map(a=>a.name),A.prints.filter(p=>p.module===v.module).map(p=>p.qualified_name)));
   for(const a of aud)ck("native.standard_axioms."+a.name,a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  }else{
   ck("native.failed_no_object."+n.name,v.exit_code!==0&&v.object_sha256===null&&v.object_bytes===null);
   if(n.name==="eight_four_outgoing_70288c")ck("native.unknown_tactic_retained",fs.get("STDOUT.txt").text.includes("error: unknown tactic")&&fs.get("STDOUT.txt").text.includes("sorryAx"));
   if(n.name==="eight_fifth_5cd57c")ck("native.oom_retained",fs.get("STDOUT.txt").text===""&&fs.get("STDERR.txt").text==="INTERNAL PANIC: out of memory\n"&&aud.length===0);
  }
 }
 ck("native.current_pass_total",passed===5);
 ck("native.current_clean_total",clean===11);
 const get=n=>records.get("W20ScalarT240."+n);
 for(const [name,width] of [
  ["Terminal73ElevenNineIncoming.incoming_run_nine_fifth_lower",6],
  ["Terminal73ElevenEightFourIncoming.incoming_run_eight_four_sixth_lower",7],
  ["Terminal73ElevenEightFourOutgoing.run_eight_four_selection",5],
  ["Terminal73ElevenEightFourOutgoing.run_eight_four_sixth_upper",6],
  ["Terminal73ElevenEightFourClosed.joined_runs_eight_four_impossible",7],
  ["Terminal73ElevenFifthClosed.caps_third11_fifth_reduced",6],
  ["Terminal73ElevenEightFourClosed.caps_third11_eight_four_false",7],
  ["Terminal73ElevenEightFourClosed.caps_third11_fifth_five_nine",7],
  ["Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp",5]
 ])ck("semantic.width."+name,get(name)?.type.includes("(hw : "+width+"≤width)"));
 const joined=get("Terminal73ElevenEightFourClosed.joined_runs_eight_four_impossible");
 ck("semantic.same_word_incoming",joined.type.includes("Run base width U V A si"));
 ck("semantic.same_word_outgoing",joined.type.includes("Run base width A B C D so"));
 ck("semantic.lower_upper_calls",joined.body.includes("run_eight_four_sixth_upper")&&joined.body.includes("incoming_run_eight_four_sixth_lower"));
 ck("semantic.no_six_value_join",!joined.full.includes("Terminal77FourReturnRefined")&&!joined.full.includes("six_cover"));
 const actual=get("Terminal73ElevenEightFourClosed.caps_third11_eight_four_false");
 for(const [v,p] of [["U",71],["V",72],["A",73],["B",74],["C",75],["D",76]])ck("semantic.actual_row."+v,actual.body.includes("let "+v+" := rows.getD (b+"+p+") []"));
 ck("semantic.actual_both_caps",actual.body.includes("Terminal73WholeIncoming.caps_run width rows hc b hb")&&actual.body.includes("Terminal73WholeSuffix.caps_run width rows hc b hb"));
 const sharp=get("Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp");
 ck("semantic.sharp_actual_old_entry",sharp.body.includes("caps_third11_three_eight_one_cut")&&sharp.body.includes("hw cut.2"));
 ck("semantic.sharp_six_cover",sharp.body.includes("caps_phase76_zero_four_fifth_six_cover"));
 const incol=get("Terminal73WholeIncoming.Column"),outcol=get("Terminal73WholeSuffix.Column");
 ck("semantic.incoming_delay",get("Terminal73WholeIncoming.Run").body.includes("(C.getD (i-1) 0)"));
 ck("semantic.outgoing_index",get("Terminal73WholeSuffix.Run").body.includes("(C.getD i 0) (D.getD i 0)"));
 ck("semantic.incoming_bound_order",get("Terminal73WholeIncoming.Bounded").body.includes("s.loA ≤ 1 ∧ s.hiA ≤ 1 ∧ s.loB ≤ 1 ∧ s.hiB ≤ 1 ∧\n  s.loC ≤ 1 ∧ s.hiC ≤ 1"));
 ck("semantic.outgoing_bound_order",get("Terminal73WholeSuffix.Bounded").body.includes("s.loA ≤ 1 ∧ s.hiA ≤ 1 ∧ s.loB ≤ 1 ∧ s.hiB ≤ 1 ∧\n  s.loC ≤ 1 ∧ s.hiC ≤ 1"));
 ck("semantic.incoming_hb",incol.body.includes("s.hiB = (y+r.hiB)/10"));
 ck("semantic.outgoing_hc",outcol.body.includes("s.hiC = (c+n.hiC)/10"));
 ck("semantic.actual_incoming_scalar",get("Terminal73WholeIncoming.actualState").body.includes("highCarryAt C (scalarCarry (base+73)) (i-1)"));
 ck("semantic.actual_outgoing_scalar",get("Terminal73WholeSuffix.actualState").body.includes("highCarryAt A (scalarCarry (base+73)) i"));
 ck("semantic.findings_count",bundle.argument.findings.length===20);
 ck("scope.no_invocation",A.scope.native_invocations_by_reviewer===0&&A.scope.physical_evaluations===0&&A.scope.query_replays===0);
 const failures=checks.filter(c=>!c.pass);
 return {schema:"P196_CP238_EIGHT_SOURCE_COMPARISON_V1",status:failures.length?"FAILED_STATIC_CHECK":"PASS_SOURCE_PEER",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,scope:{native_invocations:0,physical_evaluations:0,query_replays:0}};
}