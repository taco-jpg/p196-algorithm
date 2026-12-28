function checkSixOneFifth(api,H,reuse){
 const checks=[]; const add=(name,pass)=>checks.push({name,pass:!!pass});
 for(const s of api.whole_sources)add("whole source "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=api.whole_sources.find(t=>t.module===r.module);
  add("source "+r.qualified_name,!!s&&r.source.git_blob===s.pin.git_blob);
  add("full span "+r.qualified_name,!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  add("byte span "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  add("assembly "+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])add(k+" pin "+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 const norm=api.called.find(r=>r.name==="norm");
 add("equation-style norm signature",norm.type==="def norm : List Nat → Nat → List Nat × Nat"&&norm.separator==="\n"&&norm.body.startsWith("  | [], c"));
 for(const r of reuse){const n=api.own.find(x=>x.name===r.name&&x.module.endsWith("Actual"));add("exact helper reuse "+r.name,!!n&&n.full===r.full&&n.full_pin.git_blob===r.full_pin.git_blob);}
 const sources=api.whole_sources.filter(s=>s.path.startsWith("source/"));
 add("two subjects",sources.length===2);
 for(const s of sources){
  add("no admitted source "+s.module,!/^\s*(sorry|admit|axiom)\b/m.test(s.source_text));
  add("fixed heartbeat "+s.module,s.source_text.includes("set_option maxHeartbeats 8000000"));
  add("fixed recursion "+s.module,s.source_text.includes("set_option maxRecDepth 10000"));
  add("sequential elaboration "+s.module,s.source_text.includes("set_option Elab.async false"));
 }
 const prints=sources.flatMap(s=>[...s.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>({module:s.module,selector:"W20ScalarT240.Terminal5SixOneSixFifth."+m[1]})));
 add("all9 print selectors",prints.length===9&&JSON.stringify(prints)===JSON.stringify(api.prints));
 const get=n=>api.own.find(r=>r.name===n);
 add("numeric supplier isolated",!/(capsB|rows)/.test(get("columns_to_profile").type));
 add("coefficient split14",get("chain_gate").body.includes("v=13")&&get("chain_gate").body.includes("unfold ChainProfile"));
 add("source split19 first",get("one_input_gate").body.includes("x=18")&&get("one_input_gate").body.includes("unfold OneFifthProfile"));
 add("source split19 second",get("six_input_gate").body.includes("x=18")&&get("six_input_gate").body.includes("unfold SixFifthProfile"));
 const actual=get("actual_columns_profile");
 for(const word of ["e5","e6","e7","e8","rec5","rec6","rec7","rec8","rec9","c8exact","columns_to_profile"])add("actual linkage "+word,actual.body.includes(word));
 add("explicit moving associativity",actual.body.includes("simpa only [Nat.add_assoc] using c8"));
 add("width5 actual premise",get("caps_phase5_six_one_six_fifth_profile").type.includes("(hw : 5≤width)"));
 add("first fifth set",get("caps_phase5_71061_fifth_cover").type.includes("getD 4 0=9 ∨")&&get("caps_phase5_71061_fifth_cover").type.includes("getD 4 0=14 ∨")&&get("caps_phase5_71061_fifth_cover").type.includes("getD 4 0=18"));
 add("second fifth set",get("caps_phase5_71066_fifth_cover").type.includes("getD 4 0=4 ∨")&&get("caps_phase5_71066_fifth_cover").type.includes("getD 4 0=8 ∨")&&get("caps_phase5_71066_fifth_cover").type.includes("getD 4 0=9"));
 add("actual cut8 zero",get("caps_phase5_six_one_six_fifth_profile").type.includes("(scalarCarry (base+8)) 4=0"));
 return {schema:"phase5-six-one-six-fifth-static-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,no_scalar_gate_execution:true,no_physical_predicate_or_query_replay:true,no_native_invocation:true};
}
