function check(A,H){const r=(function checkSourceApi(A,H){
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
})(A,H);r.checks.push(...(function additionalChecks(A) {
 const checks=[],ck=(id,p)=>checks.push({id,pass:!!p});
 const own=(m,n)=>A.own.find(x=>x.module.endsWith("."+m)&&x.name===n);
 const called=(m,n)=>A.called.find(x=>x.module.endsWith("."+m)&&x.name===n);
 const expected=["82c09504b69b56176e07f9f0668fba6700ba7322","a42053ebfc8290befff85bf8dc33939128746cbc","1c73a2e927fa24d4e18a33ea2e060eef03383be8"];
 ck("exact-three-subject-identities",A.whole_sources.slice(0,3).every((s,i)=>s.pin.git_blob===expected[i]));
 ck("exact-record-counts",A.counts.own===15&&A.counts.called===29&&A.counts.whole_sources===19&&A.counts.prints===9);
 for(const s of A.whole_sources.slice(0,3)){
  for(const m of s.source_text.matchAll(/^import (P196\.[^\n]+)/gm))ck("own-import-bound:"+s.module+":"+m[1],A.whole_sources.some(x=>x.module===m[1]));
  ck("fixed-heartbeat:"+s.module,s.source_text.includes("set_option maxHeartbeats 8000000"));
  ck("fixed-recdepth:"+s.module,s.source_text.includes("set_option maxRecDepth 10000"));
  ck("no-extra-axiom:"+s.module,!/^\s*(?:axiom|constant|opaque|unsafe)\b/m.test(s.source_text));
 }
 const inc=own("Terminal73ElevenEightTenIncoming","incoming_run_eight_ten_seventh_tight");
 ck("incoming-width-eight",inc.type.includes("(hw : 8≤width)"));
 ck("incoming-delayed-output-cut",inc.type.endsWith("C.getD 6 0+(s 8).hiC≤17"));
 ck("incoming-preserves-full-run",inc.type.includes("(hr : Run base width A B C s)"));
 ck("incoming-trap-at-terminal-admissible",inc.body.includes("base width A B C s whole 8 (by decide) hw trap"));
 ck("incoming-local-typed-columns",["col5 : Column (s 5) (s 6)","col6 : Column (s 6) (s 7)","col7 : Column (s 7) (s 8)"].every(x=>inc.body.includes(x)));
 ck("incoming-maximal-entry-exact",inc.body.includes("⟨low8,entry.2.2.2,highOne,previous8⟩"));
 const oa=own("Terminal73ElevenEightHighSeventh","high_seventh_arithmetic");
 ck("outgoing-tight-upper-retained",oa.type.includes("(upper : a+h≤17)"));
 ck("outgoing-distinct-reverse-cut-bits",oa.type.includes("(ev : v=(b+j)/10)"));
 ck("outgoing-exact-six-field-conclusion",oa.type.includes("a=13 ∧ h=0 ∧ b=7 ∧ v=0 ∧ c=8 ∧ w=1"));
 const out=own("Terminal73ElevenEightHighSeventh","run_eight_high_seventh_profile");
 ck("outgoing-width-seven",out.type.includes("(hw : 7≤width)"));
 ck("outgoing-late-seventh-row",out.type.includes("(late : D.getD 6 0=18)"));
 ck("outgoing-forward-six-low-cuts",["lowA6 : (s 6).loA=1","lowB6 : (s 6).loB=0","lowC6 : (s 6).loC=1"].every(x=>out.body.includes(x)));
 const actual=own("Terminal73ElevenEightHighSeventhActual","caps_third11_eight_high_seventh_profile");
 ck("actual-same-caps-base-width",actual.type.includes("(hc : capsB width rows=true)")&&actual.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")&&actual.type.includes("(hw : 8≤width)"));
 ck("actual-exact-specified-carry-premise",actual.type.includes("(high : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1)"));
 ck("actual-two-canonical-runs",actual.body.includes("Terminal73WholeIncoming.caps_run width rows hc base hb")&&actual.body.includes("caps_run width rows hc base hb"));
 ck("actual-late-prefix-built-not-assumed",actual.body.includes("have entry6 : D.take 6=[1,2,0,4,13,9] := by"));
 ck("actual-direct-late-endpoint-binding",actual.body.includes("Terminal76FifthThirteenNine.caps_phase76_1204139_next\n    width rows hc base hb (by omega) entry6"));
 ck("actual-final-eight-conjuncts",actual.body.includes("exact ⟨pa,ph,pb,pv,pc,pw,late.1,late.2⟩"));
 ck("incoming-state-cut8-is-row73-cut7",called("Terminal73WholeIncomingActual","actualState").body.includes("hiC := highCarryAt C (scalarCarry (base+73)) (i-1)")&&8-1===7);
 ck("outgoing-state-cut7-is-row73-cut7",called("Terminal73WholeSuffixActual","actualState").body.includes("hiA := highCarryAt A (scalarCarry (base+73)) i"));
 ck("ed316-exact-author-supplier",called("Terminal76FifthThirteenNineActual","caps_phase76_1204139_next").source.git_blob==="ed3164dff253e89b9bd987d845fbe8d16185e90f");
 ck("norm-equation-api-split",called("Spec","norm").type==="def norm : List Nat → Nat → List Nat × Nat"&&called("Spec","norm").body.startsWith("  | [], c =>"));
 return checks;
})(A));r.schema='p196-root-cp242-seventh-independent-comparison-v1';r.count=r.checks.length;r.passed=r.checks.filter(x=>x.pass).length;r.failed=r.checks.filter(x=>!x.pass);r.execution={native:0,physical:0,guard:0,queries:0};return r;}
