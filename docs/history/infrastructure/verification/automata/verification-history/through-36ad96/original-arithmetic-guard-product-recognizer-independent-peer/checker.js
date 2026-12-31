function(I,H){
 const checks=[];const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}: {})});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x; const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const audit=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>"P196.OriginalArithmeticGuard."+x[1]);
 const begins=s=>[...s.matchAll(/^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected)\s+)?(?:def|abbrev|theorem|structure|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm)].map(x=>x[1]);
 for(const s of I.subjects){
  ck(s.key+".whole_pin",eq(H.textPin(s.full_source),s.source));
  ck(s.key+".imports",eq(imports(s.full_source),s.imports));
  ck(s.key+".declaration_order",eq(begins(s.full_source),s.expected_names));
  ck(s.key+".audit_order",eq(audit(s.full_source),s.audits));
  ck(s.key+".audit_unique",new Set(s.audits).size===s.audits.length);
  ck(s.key+".no_sorry_or_axiom",!/\b(sorry|admit)\b|^\s*(axiom|opaque)\s/gm.test(s.full_source));
  ck(s.key+".no_native_or_external_eval",!/\bnative_decide\b|#eval|\bunsafe\b|\bimplemented_by\b/.test(s.full_source));
  ck(s.key+".autoImplicit_false",s.full_source.includes("set_option autoImplicit false"));
  ck(s.key+".async_false",s.full_source.includes("set_option Elab.async false"));
  ck(s.key+".no_candidate_import",!s.imports.some(x=>/W20|T240|Construction/.test(x)));
  for(const d of s.declarations){ck(s.key+"."+d.name+".whole_body",s.full_source.includes(d.full));ck(s.key+"."+d.name+".whole_type",d.full.startsWith(d.full_type)&&d.full_type.length>0);ck(s.key+"."+d.name+".single_declaration",begins(s.full_source).filter(x=>x===d.name).length===1);}
  for(const a of s.audits)ck(s.key+"."+a+".declared",s.expected_names.includes(a.split(".").pop()));
 }
 const n=I.numeric_supplier;ck("numeric.whole_pin",eq(H.textPin(n.full_source),n.source));ck("numeric.imports",eq(imports(n.full_source),n.imports));ck("numeric.audit_count",n.audits.length===13);ck("numeric.uncompiled_qualification",n.scope.includes("does not claim"));
 for(const d of n.contracts){ck("numeric."+d.name+".full_contract",n.full_source.includes(d.full)&&d.full.startsWith(d.full_type));ck("numeric."+d.name+".unique",begins(n.full_source).filter(x=>x===d.name).length===1);}
 for(const d of I.original_definitions){ck(d.module+".pin",eq(H.textPin(d.raw),d.pin));const r=I.core_transitive_closure.find(r=>r.module===d.module);ck(d.module+".accepted_binding",r&&eq(r.source,d.pin));ck(d.module+".readback",d.readback===true);}
 const by=new Map(I.accepted_binding_full.records.map(r=>[r.module,r]));
 for(const r of I.core_transitive_closure){ck(r.module+".binding_literal",eq(r,by.get(r.module)));ck(r.module+".original37",r.accepted_evidence==="Original37 exact custody; PR516 commit4789a79820f276fb070458f719352aa8654484b6");ck(r.module+".object_pin",/^[0-9a-f]{40}$/.test(r.object.git_blob)&&/^[0-9a-f]{64}$/.test(r.object.sha256)&&r.object.bytes>0);for(const m of r.imports)ck(r.module+".import."+m,m==="Std"||I.core_transitive_closure.some(x=>x.module===m));}
 ck("closure.exact13",I.core_transitive_closure.length===13);
 ck("sdk.full_pin",eq(H.textPin(I.official_nat_div_source.full_source),I.official_nat_div_source.pin));
 ck("sdk.div_eq_order",I.official_nat_div_source.full_source.includes("protected theorem div_eq_of_lt_le (lo : k * n ≤ m) (hi : m < (k + 1) * n) : m / n = k"));
 const p=I.subjects[0].full_source,r=I.subjects[1].full_source;
 const fragments=[
 ["product_pack","a.val * K + b.val"],["product_left","s.val / K"],["product_right","s.val % K"],["product_size",": DFA (N * K)"],["product_same_input","(B.step (rightState B.positive s) q)"],["product_same_center","(B.final (rightState B.positive s) c)"],["product_all_width","intro L q hq hw"],["product_closed","⟨ha L q hq a, hb L q hq b⟩"],["product_safe","ha L q hq ((intersection_accepts A B _).mp hw).1"]
 ];
 for(const [k,v]of fragments)ck(k,p.includes(v));
 const rf=[["state66","(s : Fin 66)"],["step_same_left_fold","(10 * (s.val % 33) + q) % 33"],["parity_toggle","if s.val < 33 then 33 else 0"],["center_none","| none => (11 * (s.val % 33)) % 33"],["center_even","(20 * (s.val % 33) + x) % 33"],["center_odd","(2 * (s.val % 33) + 10 * x) % 33"],["literal_exception0","w.pairs = [7] ∧ w.center = some 18"],["literal_exception1","w.pairs = [15] ∧ w.center = some 16"],["guard264","def guardRecognizer : DFA 264 := union arithmeticDFA exceptionDFA"],["exact_guard_endpoint","rw [union_accepts, arithmetic_accepts, exception_accepts, exceptionWords_iff]"]];
 for(const [k,v]of rf)ck(k,r.includes(v));
 ck("numeric.same_left_fold",n.full_source.includes("xs.foldl (fun a q => (10 * a + q) % 33) 0"));
 ck("numeric.value_bridge",n.full_source.includes("V w % 33 = foldedResidue33 w"));
 ck("numeric.original_closure",n.full_source.includes("(ha : Admissible L q) (hg : G (foldPrefix L q))")&&n.full_source.includes("G (foldPrefix (nextWidth q L) (nextColumns q L))"));
 ck("numeric.ready_explicit",n.full_source.includes("theorem G_stepWord (w : Word) (hr : Ready w) (hg : G w)"));
 ck("original_dfa_type",I.original_definitions[1].raw.includes("step : Fin N → Nat → Fin N")&&I.original_definitions[1].raw.includes("final : Fin N → Option Nat → Bool"));
 ck("original_fold_type",I.original_definitions[2].raw.includes("def foldPrefix (L : Nat) (q : Nat → Nat) : Word"));
 ck("source_no_final_wlog_claim",!begins(p+"\n"+r).some(x=>/wlog|noDFA|no_dfa|no_palindrome/i.test(x)));
 ck("paper_scope",I.original_target_statement.body.includes("Product with ANY putative Closed/Safe DFA"));
 for(const[k,v]of Object.entries(I.execution))ck("zero."+k,v===0);
 return {schema:"P196_ORIGINAL_GUARD_PRODUCT_RECOGNIZER_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
