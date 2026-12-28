return function check(input,H,U) {
 const checks=[];const ok=(scope,name,pass)=>checks.push({scope,name,pass:!!pass});
 const norm=s=>s.replace(/\s+/g," ").trim(),b=input.bodies;
 for(const[k,s]of Object.entries(b))ok("binding","exact body "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]));
 const c=U.signature(b.constructor,"original24_inputs_of_current_prefix");
 const ca=U.signature(b.constructorAudit.replace(/\bexample\b/,"theorem imported_constructor"),"imported_constructor");
 ok("constructorPeer","full9",c.names.join(",")==="tau,L,r,d,hd,hL,hr0,hr1,hcurrent");
 ok("constructorPeer","whole imported type",norm(c.source_type)===norm(ca.source_type));
 ok("constructorPeer","all nine audit operands",norm(b.constructorAudit).includes("original24_inputs_of_current_prefix tau L r d hd hL hr0 hr1 hcurrent"));
 ok("constructorPeer","exact physical import",b.constructor.startsWith("import P196.Direct196Nongrowth.SelectedSeedReturnBinding\n"));
 const rec=s=>s.slice(s.indexOf("structure Original24Inputs"),s.indexOf("\ndef SeedSelected"));
 ok("constructorPeer","literal original record definition",rec(b.originalSpec)===rec(b.selectedBinding));
 const fields=[...rec(b.selectedBinding).matchAll(/^  ([A-Za-z][A-Za-z0-9]*) :/gm)].map(x=>x[1]);
 const block=b.constructor.slice(b.constructor.indexOf("let q : Original24Inputs tau := {"),b.constructor.indexOf("\n  }",b.constructor.indexOf("let q : Original24Inputs tau := {")));
 const assigned=[...block.matchAll(/\b([A-Za-z][A-Za-z0-9]*) := ([A-Za-z][A-Za-z0-9]*)/g)].filter(x=>x[1]!=="q").map(x=>[x[1],x[2]]);
 ok("constructorPeer","all23 record fields explicit",fields.length===23&&assigned.length===23&&fields.every((f,i)=>assigned[i][0]===f&&assigned[i][1]===f));
 ok("constructorPeer","existing canonical_exists full2",U.signature(b.foundation,"canonical_exists").names.join(",")==="n,hn");
 ok("constructorPeer","canonical_exists actual return",norm(U.signature(b.foundation,"canonical_exists").returnType)==="∃ d L, Canonical n d L");
 ok("constructorPeer","existing orbit_positive full3",U.signature(b.foundation,"orbit_positive").names.join(",")==="n,hn,k");
 for(const [k,x,X]of [[5,"c","C"],[4,"b","B"],[3,"f","U"],[2,"a","V"],[1,"e","W"]]){
  ok("constructorPeer","literal earlier witness tau-"+k,norm(b.constructor).includes("obtain ⟨"+x+", "+X+", h"+x+"⟩ := DecimalDigits.canonical_exists (orbit 196 (tau - "+k+")) (DecimalDigits.orbit_positive 196 (by decide) (tau - "+k+"))"));
 }
 ok("constructorPeer","current row exact with three rfl",b.constructor.includes("exact ⟨q, rfl, rfl, rfl⟩"));
 ok("constructorPeer","no width choices or predecessor invention",!b.constructor.includes("Nat.find")&&!b.constructor.includes("Classical.choose"));
 ok("constructorPeer","explicit current prefix remains input",c.names.includes("hcurrent")&&c.source_type.includes("[1,7,15,11,r]"));
 ok("constructorPeer","no seed supplier theorem",!/^theorem.*(?:seed|global)/m.test(b.constructor));
 ok("constructorPeer","no new holes/custom axioms",!/(?:^|\s)(sorry|admit|axiom)(?:\s|$)/m.test(b.constructor+"\n"+b.constructorAudit));
 const gs=U.signature(b.globalSource,"global_not_nine_fifteen_seventeen_original24");
 const ga=U.signature(b.globalAudit.replace(/\bexample\b/,"theorem imported_global"),"imported_global");
 const parent=U.signature(b.parentSource,"global_not_nine_fifteen_seventeen_next_ne_nine");
 const local=U.signature(b.local17,"nongrowing_reflected_zero_one_one_high_exit");
 ok("globalAuthor","original full8",gs.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 ok("globalAuthor","whole imported global type",norm(gs.source_type)===norm(ga.source_type));
 ok("globalAuthor","audit applies all8",b.globalAudit.includes("global_not_nine_fifteen_seventeen_original24 t ell W d e g hCommon hK3"));
 ok("globalAuthor","entire same-witness parent retained",norm(gs.returnType).startsWith(norm(parent.returnType)+" ∧"));
 ok("globalAuthor","local supplier full17",local.names.length===17);
 ok("globalAuthor","same parent witnesses reused",b.globalSource.includes("hFourthBranch, hNotNineBranch, ?_⟩"));
 ok("globalAuthor","actual non-nine supplied by prior branch",b.globalSource.includes("hNotNineBranch hEleven hcU hcT hcR hTwo hFifteen hSeventeen"));
 ok("globalAuthor","actual canonical current row",b.globalSource.includes("canonical_admissible (orbit 196 (t - 6)) p L hp"));
 ok("globalAuthor","both actual successor admissibilities",b.globalSource.includes("admissible_next u L hu")&&b.globalSource.includes("admissible_next (T u L) L hT"));
 ok("globalAuthor","unchanged seven-projection continuation",b.globalSource.includes("hOld.1.1.1.1.1.1.1"));
 ok("globalAuthor","lower100 actual conjunction",b.globalSource.includes("⟨hContinuation.1, hTLow, hContinuation.2.1⟩"));
 ok("globalAuthor","G17 actual equality retained",b.globalSource.includes("have hG17 : Q u L 3 = 17 := hSeventeen"));
 ok("globalAuthor","both future cases examined",b.globalSource.includes("rcases hCases with ⟨hU, hTBack, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩"));
 ok("globalAuthor","reflected011 exact target",norm(b.globalSource).includes("have hReflected : carry u (L - 4) = 0 ∧ carry (T u L) (L - 4) = 1 ∧ carry (R u L) (L - 4) = 1"));
 ok("globalAuthor","local17 all operands",norm(b.globalSource).includes("u (T u L) (R u L) L 4 hu hT hR (by omega) hcU hcT hcR rfl rfl hLow hReflected hNotNine"));
 const reduce=(s,pairs)=>{s=norm(s);for(const[a,z]of pairs)s=s.split(a).join(z);return s;};
 const lt=reduce(local.returnType,[["carry u (L - (i + 1))","UB5"],["carry v (L - (i + 1))","VB5"],["carry r (L - (i + 1))","RB5"],["nextColumns r L i","G4"],["carry u (i + 1)","U5"],["carry v (i + 1)","V5"],["carry r (i + 1)","R5"],["u i","U4"],["v i","V4"],["r i","R4"]]);
 const dt=reduce(input.definitions.seventeenFourth.split("Prop :=")[1],[["carry (T u L) (L - 5)","VB5"],["carry (R u L) (L - 5)","RB5"],["carry u (L - 5)","UB5"],["carry (T u L) 5","V5"],["carry (R u L) 5","R5"],["carry u 5","U5"],["Q u L 4","G4"],["T u L 4","V4"],["R u L 4","R4"],["u 4","U4"]]);
 ok("globalAuthor","all ten local conclusion fields preserved",lt===dt);
 ok("globalAuthor","exact same-history prefix fields",b.globalSource.includes("rw [hPrefix.1, hPrefix.2.1, hU2, hU3]"));
 ok("globalAuthor","original24 current time and row unchanged",norm(b.globalSource).includes("(t - 6) L (u 4) p hp (by omega) (by have h := hNew.1; omega) hNew.2.1 hCurrent"));
 ok("globalAuthor","constructed record identities retained",b.globalSource.includes("exact ⟨hNew, q, hdEq, hLEq, hrEq⟩"));
 ok("globalAuthor","r6 not imposed",!gs.returnType.includes("q.r = 6"));
 ok("globalAuthor","no new holes/custom axioms",!/(?:^|\s)(sorry|admit|axiom)(?:\s|$)/m.test(b.globalSource+"\n"+b.globalAudit));
 const findings=[
  {scope:"constructorPeer",topic:"domain",statement:"Exactly nine inputs retain one supplied current canonical row, width, coefficient bounds and exact five-column prefix."},
  {scope:"constructorPeer",topic:"witnesses",statement:"All five earlier digit functions and widths come from the existing actual-orbit positivity and canonical representation theorems at literal truncated times tau-5 through tau-1."},
  {scope:"constructorPeer",topic:"fields",statement:"The literal Original24 record has23 fields, all supplied explicitly. Current d,L,r are definitionally unchanged; no temporal or width witness is guessed."},
  {scope:"constructorPeer",topic:"qualification",statement:"The current prefix remains an assumption. This is not a universal SeedSelected supplier or a selected-r6 result; source compilation is pending."},
  {scope:"globalAuthor",topic:"domain",statement:"The original full8 domain and every prior conclusion remain at the same existentialp,L. The appended implication is restricted to actualU3eleven andG3seventeen."},
  {scope:"globalAuthor",topic:"reflected",statement:"The preserved ElevenFuture alternatives are G3=16+backR with reflectedU/T=0/1, or G3eighteen. G3seventeen eliminates the second and forces reflectedRone in the first."},
  {scope:"globalAuthor",topic:"local",statement:"The complete full17 supplier receives all three admissible actual rows, three nongrowth clocks, current successor equalities, lower100, reflected011 and the already supplied actual non-nine output."},
  {scope:"globalAuthor",topic:"result",statement:"All ten local fields are retained, including U4 in7..8, next lower011 and three exact balances; following reflected bits remain unconstrained except by these balances."},
  {scope:"globalAuthor",topic:"same_record",statement:"ThreeZeroPrefix supplies current coefficients1,7; the original branch supplies15,11. Together with U4 in7..8 this supplies the current-prefix constructor at t-6, preserving p,L,U4."},
  {scope:"globalAuthor",topic:"boundary",statement:"No Original24 r6 selector, stronger future seed or unconditional original-case exclusion is inferred. The new theorem supplies an actual conditional seed record with r7/8."}
 ];
 return{schema:"root370-original24-constructor-peer-global-author-report-v1",status:checks.every(c=>c.pass)?"SOURCE_CHECKS_PASS_UNCOMPILED":"SOURCE_CHECKS_FAIL",checks,findings,scopeCounts:Object.fromEntries(["binding","constructorPeer","globalAuthor"].map(k=>[k,checks.filter(x=>x.scope===k).length])),scopeFindings:Object.fromEntries(["constructorPeer","globalAuthor"].map(k=>[k,findings.filter(x=>x.scope===k).length])),sourceConstructions:{constructor:1,global:1},sourceEdits:0,comparisons:1,failedComparisons:checks.every(x=>x.pass)?0:1,nativeInvocations:0,sourcePins:{constructor:input.pins.constructor,constructorAudit:input.pins.constructorAudit,globalSource:input.pins.globalSource,globalAudit:input.pins.globalAudit},attribution:"Root selected-source peer of387 constructor; Root author review of its new global8. Existing proof suites and native runs are not replayed."};
}