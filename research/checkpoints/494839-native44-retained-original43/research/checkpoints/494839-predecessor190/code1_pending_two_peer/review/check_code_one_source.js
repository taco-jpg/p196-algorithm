function reviewCodeOneSource(input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(label,pass){checks.push({label,pass:!!pass});}
 const all=[input.source,...input.refs],byPin=Object.fromEntries(all.map(d=>[d.pin.git_blob,d]));
 for(const d of all)ck("whole-source-pin:"+d.module,eq(H.pin(d.text),d.pin));
 const names=["codeOneHead","codeOneNext","two_one_rows_common_head","head_gate_forces_one","head_forward","caps_code_one_head_excluded","caps_code_one_filtered_two_excluded","caps_code_one_pending_two_excluded","caps_gate_filtered_code_one"];
 const text=input.source.text;
 ck("all-nine-complete-declarations",eq([...text.matchAll(/^(?:def|theorem) ([^\s:(]+)/gm)].map(m=>m[1]),names));
 ck("seven-exact-print-commands",eq([...text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names.slice(2)));
 ck("exact-three-imports",eq([...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[
  "P196.W20ScalarT240.Terminal22Selected16GateCompatibleFinite",
  "P196.W20ScalarT240.Terminal22Selected16InitialGateFiltered",
  "P196.W20ScalarT240.ActualPrefixForward"]));
 ck("exact-namespace",text.includes("namespace W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion\n"));
 ck("explicit-autoImplicit-false",text.includes("set_option autoImplicit false"));
 ck("explicit-async-false",text.includes("set_option Elab.async false"));
 ck("three-closed-kernel-proof-terms",(text.match(/decide \+kernel/g)||[]).length===3);
 ck("no-admitted-or-native-proof",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(text));
 for(const a of input.own.concat(input.called)){
  const d=byPin[a.source.git_blob],at=d.text.indexOf(a.full);
  ck("full-record-present:"+a.qualified_name,at>=0);
  ck("full-record-reconstructs:"+a.qualified_name,a.type+a.separator+a.body===a.full);
  ck("full-record-pin:"+a.qualified_name,eq(H.pin(a.full),a.full_pin));
  ck("type-pin:"+a.qualified_name,eq(H.pin(a.type),a.type_pin));
  ck("body-pin:"+a.qualified_name,eq(H.pin(a.body),a.body_pin));
  ck("exact-byte-start:"+a.qualified_name,at>=0&&H.utf8(d.text.slice(0,at)).length===a.start_byte);
  ck("exact-byte-end:"+a.qualified_name,at>=0&&H.utf8(d.text.slice(0,at+a.full.length)).length===a.end_byte);
  ck("correct-current-source-file:"+a.qualified_name,a.source_file===d.path);
 }
 const gate=input.gateAPI.own.concat(input.gateAPI.called);
 const preservedFields=["name","qualified_name","full","type","separator","body","source","start_byte","end_byte","full_pin","type_pin","body_pin"];
 for(const a of input.called){const old=gate.find(x=>x.qualified_name===a.qualified_name);if(old)ck("inherited-gate4-complete-record:"+a.qualified_name,preservedFields.every(k=>eq(a[k],old[k])));}
 const own=Object.fromEntries(input.own.map(x=>[x.name,x]));
 const norm=x=>x.replace(/\s+/g,"");
 const code="1=highCarry(b+22)(rows.getD(b+22)[])12+2*highCarry(b+23)(rows.getD(b+23)[])12+4*highCarry(b+24)(rows.getD(b+24)[])12";
 for(const name of names.slice(5)){
  const a=own[name];
  ck("same-actual-code-premise:"+name,norm(a.type).includes(code));
  ck("same-caps-premise:"+name,norm(a.type).includes("(hc:capsBwidthrows=true)"));
  ck("same-base-domain:"+name,norm(a.type).includes("(hb:b=0∨b=80∨b=160)"));
  ck("explicit-width15:"+name,norm(a.type).includes("(hw15:15≤width)"));
  ck("no-phase27-or36-premise:"+name,!/\bh27\b|\bh36\b/.test(a.type));
 }
 ck("source-gate-helper-finite-bit-domain",own.head_gate_forces_one.type.includes("∀ c : Fin 2, gateOne 1 codeOneHead c.val=true → c.val=1"));
 ck("head-bridge-same-actual-carry",own.caps_code_one_head_excluded.body.includes("have hactual' : c.val=highCarry (b+22) (rows.getD (b+22) []) 13 := hactual"));
 ck("head-bridge-same-inlet-rewrite",own.caps_code_one_head_excluded.body.includes("rw [hactual',←hhead]"));
 ck("head-bridge-existing-actual-forward",norm(own.caps_code_one_head_excluded.body).includes("caps_forward_prefixwidthrowshcbhb22(bydecide)13(bydecide)(byomega)13(bydecide)"));
 ck("head-bridge-existing-packed-gates",norm(own.caps_code_one_head_excluded.body).includes("caps_packed_future_gateswidthrowshcbhbhw15(⟨1,bydecide⟩:Fin8)hcode"));
 ck("phase23-gate-selected",own.caps_code_one_head_excluded.body.includes("have bad := gates.2.1.1"));
 ck("natural-division-contradiction",norm(own.caps_code_one_head_excluded.body).includes("haveimpossible:(10+highCarry(b+23)(rows.getD(b+23)[])13)/10=0:=of_decide_eq_truebad"));
 ck("actual-take14-to13-projection",norm(own.caps_code_one_filtered_two_excluded.body).includes("List.take_take,Nat.min_eq_left(bydecide:13≤14)"));
 ck("prior-filtered-ten-list-theorem",own.caps_code_one_filtered_two_excluded.body.includes("rw [filtered_two_code_one] at hmem"));
 ck("original-pending-two-filter-reused",own.caps_code_one_pending_two_excluded.body.includes("caps_pending_two_mem width rows hc b hb hw15"));
 ck("final-cover-same-alternatives",own.caps_gate_filtered_code_one.body.includes("rcases hcover with hTwo | hFresh | hThird"));
 ck("fresh-branch-unchanged",own.caps_gate_filtered_code_one.body.includes("exact Or.inl hFresh"));
 ck("third-original-membership-recovered",own.caps_gate_filtered_code_one.body.includes("(List.mem_filter.mp hThird).1"));
 ck("same-third-singleton-actual-inlet-reused",own.caps_gate_filtered_code_one.body.includes("caps_pending_third_one_exact width rows hc b hb hw15"));
 ck("final-statement-retains-fresh",own.caps_gate_filtered_code_one.type.includes("members (Terminal22Selected16Fresh.forcedTree 22 1)"));
 ck("final-statement-retains-exact-third",own.caps_gate_filtered_code_one.type.includes("take 15=thirdOneRow ∧"));
 ck("final-statement-retains-actual-H15",own.caps_gate_filtered_code_one.type.includes("highCarry (b+22) (rows.getD (b+22) []) 15=1"));
 const literal=n=>JSON.parse(own[n].body.trim());
 ck("saved-arithmetic-source-literal-binding",eq(literal("codeOneHead"),input.arithmetic.source));
 ck("saved-arithmetic-target-literal-binding",eq(literal("codeOneNext"),input.arithmetic.outputs.find(o=>o.eta===1).target));
 ck("saved-two-inlet-records-only",eq(input.arithmetic.outputs.map(o=>o.eta),[0,1]));
 ck("saved-gate-outcomes-retained",eq(input.arithmetic.outputs.map(o=>o.gateOne1),[false,true]));
 ck("saved-phase22-code1",input.arithmetic.phase===22&&input.arithmetic.original_code===1);
 for(const [name,pin] of Object.entries(input.arithmetic.source_pins))ck("saved-source-identity:"+name,all.some(d=>d.pin.git_blob===pin));
 ck("author-source-argument-binding",eq(input.authorArgument.source,input.source.pin));
 ck("author-seven-endpoints",eq(input.authorArgument.declared_endpoints,names.slice(2)));
 return{schema:"p196-code1-pending-two-independent-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",
 counts:{checks:checks.length,own:input.own.length,called:input.called.length,full_Lean_texts:all.length,prints:7,closed_finite_source_claims:3,evaluated_finite_claims:0,original_arithmetic_records_bound:2,repeated_inlet_evaluations:0},
 checks,own:input.own,called:input.called,source_identities:all.map(d=>({module:d.module,path:d.path,pin:d.pin})),
 saved_arithmetic:input.arithmetic,qualification:{source_status:"NOT_INVOKED",native_calls:0,original_evaluator_invoked:false,temporal_or_classifier_calls:0,host_probes:0,width15_explicit:true,phase27_or36_premises:false,global_verdict:false}};
}