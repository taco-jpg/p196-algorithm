function checkFourZeroClosed(A,H){
 const C=(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(A,H),ck=(id,p)=>C.checks.push({id,pass:!!p});
 const own=n=>A.own.find(r=>r.name===n),called=n=>A.called.find(r=>r.name===n),conditional=own("caps_phase76_120440_false_of_return"),actual=own("caps_phase76_120440_excluded");
 ck("own-count-3",A.counts.own===3);ck("called-count-17",A.counts.called===17);ck("whole-count-14",A.counts.whole_sources===14);ck("prints-2",A.counts.prints===2);
 for(const r of [conditional,actual]){
  ck("same-caps:"+r.name,r.type.includes("(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)"));
  ck("same-base:"+r.name,r.type.includes("(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)"));
  ck("width-seven:"+r.name,r.type.includes("(hw : 7≤width)"));
  ck("exact-entry:"+r.name,r.type.includes("(hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0])"));
  ck("false-result:"+r.name,/:\s*False\s*$/.test(r.type));
 }
 ck("conditional-actual-required-cut",conditional.type.includes("(hrequired : highCarryAt (rows.getD (base+79) [])")&&conditional.type.includes("(scalarCarry (base+79)) 4=0)"));
 ck("outer-no-required-cut-premise",!actual.type.includes("hrequired"));
 ck("selection-same-cut",conditional.body.includes("hentry hrequired"));
 ck("same-actual-depth7",conditional.body.includes("76 (by decide) (by decide) 7 (by decide) hw"));
 ck("bound-from-retained-cases",conditional.body.includes("v=9 ∨ v=18 := selected.1"));
 ck("zero-step-binary-port",conditional.body.includes("zero_seventh_step76 v a vb f76.1"));
 ck("case-nine-shared-actual-port",conditional.body.includes("a ab q77 selected.2"));
 ck("case-eighteen-shared-zero",conditional.body.includes("0 (by decide) q77 selected.2"));
 ck("outer-same-actual-depth6",actual.body.includes("76 (by decide) (by decide) 6 (by decide) (by omega)"));
 ck("outer-prefix-from-step",actual.body.includes("zero_step76 a f76.1"));
 ck("outer-cut-same-prefix",actual.body.includes("width rows hc base hb (by omega) prefix4"));
 ck("outer-cut-passed",actual.body.includes("hw hentry required"));
 ck("supplier-depth7",called("caps_phase76_120440_next_of_return").type.includes("(hw : 7≤width)"));
 ck("shared-width6",called("caps_phase77_32484_high_sixth_false").type.includes("(hw : 6≤width)"));
 ck("cut-supplier-width4",called("caps_phase77_four_eight_inlet_zero").type.includes("(hw : 4≤width)"));
 ck("actual-inlet-definition",called("actualInlet").body.includes("(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2"));
 ck("shared-source-exact",called("caps_phase77_32484_high_sixth_false").source.git_blob==="eb59e2f17ed529b814f81459fd3b0bde1ee79b76");
 ck("transport-source-exact",called("caps_phase76_120440_next_of_return").source.git_blob==="d6e47584bb97421dbcefe195ae0e0584a7d41352");
 ck("algebra-source-exact",called("zero_seventh_step76").source.git_blob==="8a336e3b7efea6ded14945a37d859e57dc1651b4");
 ck("held-status-retained",A.qualification.genuine_held_dependency.includes("held cf44"));
 ck("no-native",A.qualification.own_native_invocations===0);
 return{schema:"p196-four-zero-exclusion-independent-comparison-v1",count:C.checks.length,passed:C.checks.filter(x=>x.pass).length,failed:C.checks.filter(x=>!x.pass),checks:C.checks};
}
