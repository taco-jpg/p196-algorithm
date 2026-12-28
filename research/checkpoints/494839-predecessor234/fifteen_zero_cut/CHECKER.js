function checkFifteenZeroExclusion(H,api,subject,local) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(t,p)=>eq(H.pin(t),p),map=new Map(api.whole_sources.map(x=>[x.module,x]));
 add("subject.exact_source",pin(subject.text,subject.pin));
 add("subject.local_readback",local.text===subject.text&&eq(local.pin,subject.pin));
 add("counts.own4",api.own.length===4);
 add("counts.called238",api.called.length===238);
 add("counts.whole37",api.whole_sources.length===37);
 add("counts.prints4",api.prints.length===4);
 for(const w of api.whole_sources)add("whole:"+w.module,pin(w.source_text,w.pin));
 for(const r of [...api.own,...api.called]){
  const id=r.qualified_name||r.full_pin.git_blob,w=map.get(r.module);
  const b=H.utf8(w.source_text),f=H.utf8(r.full),start=r.span.byte_start??r.span.start_byte,end=r.span.byte_end??r.span.end_byte;
  add("record.source:"+id,eq(r.source,w.pin));
  add("record.path:"+id,r.source_file===w.path);
  add("record.reconstruction:"+id,r.type+r.separator+r.body===r.full);
  add("record.interval:"+id,end-start===f.length&&f.every((v,i)=>b[start+i]===v));
  add("record.full_pin:"+id,pin(r.full,r.full_pin));
  add("record.type_pin:"+id,pin(r.type,r.type_pin));
  add("record.body_pin:"+id,pin(r.body,r.body_pin));
 }
 const module=subject.module;
 const imports=(subject.text.match(/^import .+$/gm)||[]).map(x=>x.slice(7));
 add("source.exact_imports",eq(imports,["P196.W20ScalarT240.Terminal73FifteenZeroCut","P196.W20ScalarT240.Terminal0TriplePullback"]));
 for(const m of imports)add("source.import_bound:"+m,map.has(m));
 add("source.no_unproved_escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s|^\s*#eval\b/m.test(subject.text));
 for(const r of api.own){
  add("own.common_caps:"+r.name,r.type.includes("(hc : capsB width rows=true)"));
  add("own.common_base:"+r.name,r.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
  add("own.complete_print:"+r.name,api.prints.some(x=>x.module===module&&x.name===r.qualified_name));
 }
 const next=api.own.find(x=>x.name==="caps_phase76_1202_next"),exc=api.own.find(x=>x.name==="caps_phase76_1202_excluded"),zero=api.own.find(x=>x.name==="caps_third15_zero_cut_excluded"),prof=api.own.find(x=>x.name==="caps_third15_one_cut_profile");
 add("scope.width4_next",next.type.includes("(hw : 4≤width)"));
 add("scope.width4_exclusion",exc.type.includes("(hw : 4≤width)"));
 add("scope.width5_zero",zero.type.includes("(hw : 5≤width)"));
 add("scope.width5_profile",prof.type.includes("(hw : 5≤width)"));
 add("boundary.true_modulo",next.type.includes("rows.getD ((b+80)%240) []"));
 add("actual.inlets_reused",next.body.includes("caps_phase76_1202_inlets width rows hc b hb hw h76"));
 add("actual.separate_four_carries",["c76","c77","c78","c79"].every(x=>next.body.includes("let "+x+" := highCarryAt")));
 add("actual.c77_one",next.body.includes("have c77e : c77=1 := cuts.1"));
 add("actual.c79_one",next.body.includes("have c79e : c79=1 := cuts.2"));
 add("actual.phase79_supplier",next.body.includes("LatePrefixBoundary.caps_phase79_partial_edge"));
 add("composition.excluded_next1730",exc.body.includes("Terminal0TriplePullback.caps_next_base_1730_excluded"));
 add("composition.exact_same_entry",exc.body.includes("caps_phase76_1202_next width rows hc b hb hw h76"));
 add("composition.prior_full_profile",prof.body.includes("caps_third15_final_profile width rows hc b hb hw hz"));
 add("composition.retains_two_correlations",prof.type.includes("take 4=[1,2,0,3]")&&prof.type.includes("take 4=[1,2,0,4]"));
 add("composition.no_fifth_lemma",!subject.text.includes("caps_third15_zero_cut_fifth"));
 add("status.no_invocations",api.invocations.numerical===0&&api.invocations.native===0&&api.invocations.physical_predicate===0);
 return{schema:"p196-fifteen-zero-cut-exclusion-author-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,scope:"Static source and API identity checks only; no arithmetic predicate or native execution."};
}