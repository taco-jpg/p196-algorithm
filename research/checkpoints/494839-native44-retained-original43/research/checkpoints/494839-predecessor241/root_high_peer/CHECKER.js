function checkRootHigh(A,H){
 const b=(function checkSourceApi(A,H){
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
})(A,H),checks=b.checks.slice();
 const ck=(id,pass)=>checks.push({id,pass:!!pass});
 const own=n=>A.own.find(x=>x.name===n),called=n=>A.called.find(x=>x.name===n);
 ck("exact-generic-source",A.whole_sources[0].pin.git_blob==="84d30ac50b039401beddb58da465c87a720d2747");
 ck("exact-actual-source",A.whole_sources[1].pin.git_blob==="b423c37b05bab90c6ce99aeda8818374dafcbc0f");
 ck("exact-own-late-supplier",called("caps_phase76_120413_candidate_profile").source.git_blob==="5ad9d16aca1ba6a757ae1df877804e0945b015db");
 ck("current-tight-source",called("caps_third11_eight_small_sixth_tight").source.git_blob==="041b725ebbac876e3df9cf51ec1d8cb75d11eb4b");
 const bounds=[...called("Bounded").body.matchAll(/s\.([A-Za-z]+)/g)].map(m=>m[1]);
 ck("bounded-field-order",JSON.stringify(bounds)===JSON.stringify(["loA","hiA","loB","hiB","loC","hiC","loD","hiD","prevB"]));
 const generic=own("run_eight_high_sixth_profile");
 ck("generic-width6",generic.type.includes("(hw : 6≤width)"));
 ck("generic-upper-retained",generic.type.includes("(upper : A.getD 5 0+(s 6).hiA≤13)"));
 ck("generic-high5-retained",generic.type.includes("(high : (s 5).hiA=1)"));
 ck("typed-column4",generic.body.includes("Column (s 4) (s 5)"));
 ck("typed-column5",generic.body.includes("Column (s 5) (s 6)"));
 ck("distinct-B-cuts",generic.body.includes("(s 5).hiB (s 6).hiB"));
 ck("same-delayed-B",generic.body.includes("[lowB5,prev5,sel.1]"));
 ck("D-forward-carry-one",generic.body.includes("simpa only [lowC5] using cd5"));
 ck("candidate-set-complete",generic.type.includes("D.getD 5 0=9 ∨ D.getD 5 0=15 ∨ D.getD 5 0=16 ∨"));
 const actual=own("caps_third11_eight_high_sixth_profile");
 ck("actual-width7",actual.type.includes("(hw : 7≤width)"));
 ck("actual-third11",actual.type.includes("getD 2 0=11"));
 ck("actual-fourth8",actual.type.includes("getD 3 0=8"));
 ck("actual-fifth8",actual.type.includes("getD 4 0=8"));
 ck("actual-genuine-high5",actual.type.includes("(high : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1)"));
 ck("actual-no-added-Run-premise",!actual.type.includes("Run "));
 ck("actual-no-added-SharpProfile-premise",!actual.type.includes("SharpProfile"));
 ck("actual-no-added-upper-premise",!actual.type.includes("(upper"));
 ck("same-caps-run",actual.body.includes("caps_run width rows hc base hb"));
 ck("same-tight-call",actual.body.includes("width rows hc base hb hw hz four"));
 ck("same-late-call",actual.body.includes("width rows hc base hb (by omega) (D.getD 5 0) sixth.2 entry6"));
 ck("actual-full-prefix5",actual.body.includes("D.take 5=[1,2,0,4,13]"));
 ck("actual-full-prefix6",actual.body.includes("D.take 6=[1,2,0,4,13,D.getD 5 0]"));
 ck("actual-D-length-selector",actual.body.includes("D.length=width := run.2.2.2.2.1"));
 ck("two-late-carries-retained",actual.body.includes("late.1,late.2.1,late.2.2"));
 for(const [row,phase]of [["A",73],["B",74],["C",75],["D",76]])ck("canonical-high-"+row,called("actualState").body.includes("hi"+row+" := highCarryAt "+row+" (scalarCarry (base+"+phase+")) i"));
 return{schema:"p196-root-eight-high-sixth-independent-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
