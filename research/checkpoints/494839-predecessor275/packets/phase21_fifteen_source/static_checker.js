function check(api,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const sources=new Map(api.whole_sources.map(x=>[x.path,x]));
 for(const s of sources.values())ck("whole:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.source_file);ck("present:"+r.qualified_name,!!s);if(!s)continue;
  ck("source:"+r.qualified_name,s.pin.git_blob===r.source.git_blob);
  ck("full_span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte_span:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 const fresh=api.whole_sources.filter(x=>x.status==="NEW_NOT_INVOKED");
 const all=fresh.map(x=>x.source_text).join("\n"),pure=fresh.find(x=>x.module.endsWith("Algebra")).source_text,actual=fresh.find(x=>x.module.endsWith("Actual")).source_text;
 ck("two_subjects",fresh.length===2);
 ck("complete_twenty_owned",api.own.length===20&&api.counts.named_own===18&&api.counts.anonymous_instances===2);
 ck("twenty_four_called",api.called.length===24);
 ck("twelve_whole",api.whole_sources.length===12);
 ck("seven_audits",JSON.stringify(fresh.flatMap(x=>x.source_text.match(/^#print axioms .+$/gm)||[]))===JSON.stringify(api.prints)&&api.prints.length===7);
 ck("no_unsound_shortcuts",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(all));
 ck("two_finite_kernel_proofs",(pure.match(/decide \+kernel/g)||[]).length===2);
 ck("main_certificate_304_bounded_cases",pure.includes("theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d"));
 ck("separate_four_bits",pure.includes("def Gate (v : Fin 19) (a b c d : Fin 2)"));
 ck("actual_width4",api.own.filter(x=>x.kind==="theorem"&&x.visibility==="public"&&x.module.endsWith("Actual")).every(x=>x.type.includes("(hw : 4≤width)")));
 ck("same_original_caps",api.own.filter(x=>x.kind==="theorem"&&x.visibility==="public"&&x.module.endsWith("Actual")).every(x=>x.type.includes("(hc : capsB width rows=true)")&&x.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")&&x.type.includes("(hentry : (rows.getD (base+21) []).take 3=[9,5,15])")));
 for(const [p,k] of [[21,"a"],[22,"b"],[23,"c"],[24,"d"]]){
  ck("actual_cut_"+p,actual.includes("have "+k+"cut : "+k+".val=highCarryAt (rows.getD (base+"+p+") [])\n      (scalarCarry (base+"+p+")) 4"));
  ck("actual_edge_"+p,actual.includes("    "+p+" (by decide) 4 (by decide) hw "+(p===24?3:4)+" (by decide)"));
 }
 ck("no_bit_identification",!/[abcd]\.val\s*=\s*[abcd]\.val/.test(actual));
 ck("accepted21_internal",actual.includes("Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb"));
 ck("accepted25_cover_internal",actual.includes("Terminal25TripleFuture.caps_phase25_third_cover width rows hc base hb"));
 ck("actual25_entry_retained",actual.includes("Terminal25TripleFuture.caps_phase25_third_cut29_profile width rows hc base hb"));
 ck("target29_actual_scalar",actual.includes("(highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)"));
 ck("gate21_same_cut",actual.includes("have gate21 : (V.val+a.val)/10=1 := rec21.symm.trans cut21"));
 ck("gate23_same_cut",actual.includes("rw [value23,←ccut] at rec23")&&actual.includes("rec23.symm.trans cuts.1"));
 ck("gate24_same_cut",actual.includes("rw [value24,←dcut] at rec24")&&actual.includes("rec24.symm.trans cuts.2"));
 ck("gate25_same_row",actual.includes("rw [value25] at gate25"));
 ck("width_crop_4443",pure.includes("(step 21 [9,5,15,v.val] a.val).take 4")&&pure.includes("(step 22 (row22 v a) b.val).take 4")&&pure.includes("(step 23 (row23 v a b) c.val).take 4")&&pure.includes("(step 24 (row24 v a b c) d.val).take 3"));
 ck("four_source_pairs",pure.includes("(v=9 ∧ a=1) ∨ (v=10 ∧ a=0) ∨ (v=14 ∧ a=0) ∨ (v=14 ∧ a=1)"));
 ck("profile_9_1",pure.includes("(v=9 ∧ a=1 ∧ c=1 ∧\n      q22=[18,11,11,0]"));
 ck("profile_10_0",pure.includes("(v=10 ∧ a=0 ∧\n      q22=[18,11,11,1]"));
 ck("profile_14_1",pure.includes("(v=14 ∧ a=1 ∧\n      q22=[18,11,11,10]"));
 ck("profile_14_0_low",pure.includes("(v=14 ∧ a=0 ∧ b=0 ∧ c=0"));
 ck("profile_14_0_high",pure.includes("(v=14 ∧ a=0 ∧ b=1 ∧ c=1"));
 ck("all_actual_scalars_retained",!actual.includes("scalarCarry 21")&&!actual.includes("scalarCarry 23")&&!actual.includes("scalarCarry 24"));
 for(const s of fresh){
  const rr=api.own.filter(x=>x.module===s.module).sort((a,b)=>a.span.char_start-b.span.char_start);
  for(let i=1;i<rr.length;i++)ck("nonoverlap:"+s.module+":"+i,rr[i-1].span.char_end<=rr[i].span.char_start);
  ck("top_level_coverage:"+s.module,(s.source_text.match(/^(?:private )?(?:theorem|def|instance)\b/gm)||[]).length===rr.length);
  ck("unchanged_limits:"+s.module,s.source_text.includes("set_option maxHeartbeats 8000000")&&s.source_text.includes("set_option maxRecDepth 100000")&&s.source_text.includes("set_option Elab.async false"));
 }
 return {schema:"phase21-fifteen-fourth-static-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_invocations:{compiler:0,diagnostic:0,physical_predicate:0,graph_replay:0}};
}
