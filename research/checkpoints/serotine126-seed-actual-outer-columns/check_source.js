function checkSource(I,C,H){
 const checks=[]; const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),R=I.records,S=R.source.content,A=R.audit.content;
 function decl(s,n){const re=new RegExp("^(?:private\\s+)?(?:theorem|def|lemma|abbrev)\\s+"+n+"\\b","gm");const m=[...s.matchAll(re)];if(m.length!==1)throw Error("declaration "+n+" count "+m.length);const start=m[0].index+m[0][0].length;const end=s.indexOf(":=",start);if(end<0)throw Error("body "+n);return s.slice(start,end);}
 for(const [n,r]of Object.entries(R))ck("complete input identity "+n,same(H(r.content),r.pin));
 ck("actual source commit",I.source_metadata.sha===C.origin);
 ck("actual requested tree",I.source_metadata.tree.sha==="a159bb8d880b9cd6e3fac70a4b6b6062aa3b023d");
 ck("actual sole prior-audit parent",same(I.source_metadata.parents.map(p=>p.sha),["164b2b61565cf9f5e70b100bc760d24229c00702"]));
 ck("exact source pair addition",I.source_delta.length===2&&I.source_delta.every(x=>x.status==="added"&&x.before===null));
 ck("source path bound",R.source.origin.commit===C.origin&&R.source.origin.entry.sha===R.source.pin.git_blob);
 ck("audit path bound",R.audit.origin.commit===C.origin&&R.audit.origin.entry.sha===R.audit.pin.git_blob);
 ck("source current pin",same(R.source.pin,C.source_pin));
 ck("audit current pin",same(R.audit.pin,C.audit_pin));
 ck("exact three direct imports",same(S.match(/^import .+$/gm),[
  "import P196.Orbit196N228Separation.SeedPrefix",
  "import P196.PaperRegularNoReturn.Bridge",
  "import P196.MovingWall.NineWireCore"]));
 ck("audit exact module",A.startsWith("import "+C.module+"\n"));
 for(const [n,s]of [["source",S],["audit",A]]){
  ck(n+" autoImplicit disabled",s.includes("set_option autoImplicit false"));
  ck(n+" async disabled",s.includes("set_option Elab.async false"));
  ck(n+" no admitted theorem or native evaluator",!/\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"")));
 }
 ck("source resolves original seed namespace",S.includes("open _root_.Orbit196N228Separation"));
 ck("audit resolves original seed namespace",A.includes("open Orbit196N228Separation"));
 ck("exact two new public declarations",(S.match(/^theorem /gm)||[]).length===2);
 ck("no new private scalar declaration",!/^private (?:theorem|def|lemma)/m.test(S));
 for(const [n,t]of Object.entries(C.types)){
  ck("literal public type "+n,decl(S,n)===t);
  ck("full literal audit "+n,A.includes("example"+t+":=\n  "+C.namespace+"."+n+" "+C.callers[n].join(" ")));
  ck("nine exact callers "+n,C.callers[n].length===9);
  ck("source axiom audit "+n,S.includes("#print axioms "+C.namespace+"."+n));
  ck("imported axiom audit "+n,A.includes("#print axioms "+C.namespace+"."+n));
  ck("bounded seam premise "+n,t.includes("(hQ : ∀ x ∈ Q 0, x ≤ 18)"));
  ck("complete 39-cell conclusion "+n,t.includes("(∀ i, i < 39 →")&&t.includes("DecimalDigits.columnSum d W i = (normalizedRoot[i]?).getD 0)"));
  ck("outer three conclusion "+n,[["0","8"],["1","13"],["2","5"]].every(([i,v])=>t.includes("DecimalDigits.columnSum d W "+i+" = "+v)));
 }
 ck("generic explicit equality",C.types.seed_canonical_outer_columns.includes("(he : N76CycleLift.seed Q a k = n)"));
 ck("generic same canonical number",C.types.seed_canonical_outer_columns.includes("(hc : DecimalDigits.Canonical n d W)"));
 ck("actual explicit Entry",C.types.actual196_seed_entry_outer_columns.includes("(he : N76CycleLift.seed Q a k = Lychrel196.orbit 196 entry)"));
 ck("actual same canonical row",C.types.actual196_seed_entry_outer_columns.includes("(hc : DecimalDigits.Canonical (Lychrel196.orbit 196 entry) d W)"));
 ck("width and clock in conclusion",C.types.actual196_seed_entry_outer_columns.includes("39 ≤ W ∧ 71 ≤ entry ∧ 2 * W ≤ entry + 7 ∧"));
 ck("template parameter k distinct from entry",C.callers.actual196_seed_entry_outer_columns.includes("k")&&C.callers.actual196_seed_entry_outer_columns.includes("entry")&&!C.types.actual196_seed_entry_outer_columns.includes("k = entry"));
 for(const [key,v]of Object.entries(C.interfaces))ck("literal called interface "+key,decl(R[v.record].content,v.name)===v.raw_type);
 const heads=/def rootHeads : List \(List Nat\) := (\[[\s\S]*?\])\s*\n\ndef outerBands/.exec(R.data.content);
 const parsed=heads?JSON.parse(heads[1]):null;
 ck("exact normalizedRoot definition",R.seedPrefix.content.includes("def normalizedRoot : List Nat := rootHeads.getD 1 []"));
 ck("complete normalized 39 cells",parsed&&same(parsed[1],C.normalized_root)&&parsed[1].length===39);
 ck("literal outer prefix 8 13 5",same(C.normalized_root.slice(0,3),[8,13,5]));
 ck("accepted normalization remains public invocation",S.includes("have hpref := seed_normalized_prefix Q a k hQ"));
 ck("actual entry rewrite preserved",S.includes("rw [he] at hpref"));
 ck("canonical number uses existing val_digits",S.includes("have hval : val 10 D = n := val_digits 10 (by decide) n"));
 ck("canonical numeral uses existing digits theorem",S.includes("(MovingWall.NineWire.digits_canonical 10 (by decide) n)"));
 ck("width and full columns use existing uniqueness",S.includes("PaperRegularNoReturn.canonical_columns_unique n d"));
 ck("list pair uses existing columnSum_list",S.includes("PaperRegularNoReturn.columnSum_list D i hiD"));
 ck("prefix lookup uses exact bounded index",S.includes("List.getElem?_take_of_lt hi")&&R.listTakeDrop.content.includes("theorem getElem?_take_of_lt"));
 ck("clock uses existing numeric196 bound",S.includes("DecimalWidthGrowth.numeric196_width_bounds entry"));
 ck("clock matches same canonical width",S.includes("have hVW : V = W := hlengthV.symm.trans hlengthW")&&S.includes("rw [hVW] at hupper"));
 ck("no occurrence witness construction",!/\b(choose|Classical\.choose|Nonempty\.some)\b/.test(S));
 ck("no asserted raw Q outer-column equality",!S.includes("columnSum d W i = (Q 0")&&!S.includes("columnSum d W 0 = (Q"));
 ck("no claimed clock100 or exact width81",!S.includes("100 ≤ entry")&&!S.includes("81 ≤ W"));
 const seed=JSON.parse(R.seedAcceptance.content);
 ck("SeedPrefix saved verification passed",seed.status==="passed"&&Object.values(seed.phases).every(p=>p.status==="passed"));
 ck("SeedPrefix exact selected module",seed.requested_build_modules.includes("P196.Orbit196N228Separation.SeedPrefix"));
 ck("SeedPrefix exact source acceptance",seed.source_modules_sha256["P196.Orbit196N228Separation.SeedPrefix"]===R.seedPrefix.pin.sha256);
 ck("SeedPrefix existing accepted replay key",seed.phases.kernel_replay.accepted_module_keys["P196.Orbit196N228Separation.SeedPrefix"]==="53de7d3ca14d41ac2596e8bae2d0d99bede2fb406d204d82948059752d509e39");
 ck("saved SeedPrefix replay was reused",seed.phases.kernel_replay.requested_replay_count===0);
 const active=JSON.parse(R.activeIntegrationBinding.content),baseline=active.completed_evidence.find(x=>x.id==="full55");
 ck("existing full55 integration binding passed",active.status==="passed"&&baseline.source_commit==="55bc77544ec2d0e22f327e8c07747779175149b5");
 for(const p of ["PaperRegularNoReturn","MovingWall","Drafts.Agent422Agent422"])ck("full55 compatible accepted project "+p,baseline.current_dependency_compatible_project_contracts.includes(p));
 ck("full55 four verifier phases passed",baseline.verifier_phases==="all four passed");
 ck("full55 postprocessor failure retained",baseline.workflow_job_conclusion==="failure"&&active.full_baseline_postprocessing.full_verifier_step_conclusion==="success");
 for(const [now,old]of [["regularBridge","full55Regular"],["nineWireCore","full55NineWire"],["decimalCompatibility","full55Compatibility"]])ck("exact current/accepted source "+now,R[now].content===R[old].content&&R[old].origin.commit===baseline.source_commit);
 const flux=JSON.parse(R.countFluxAcceptance.content);
 for(const [record,module]of [["foundation","P196.Foundations.LychrelDigitSums"],["a120Base","P196.Drafts.Agent120NeutralBandCalibration.A120Base"],["pairs","P196.LatticeBand.Pairs"],["first228Target","P196.N228CycleLift.Target"]])ck("accepted CountFlux closure "+record,flux.source_identity.source_closure[module]?.sha256===R[record].pin.sha256);
 ck("accepted normalization low port retained in provider",R.seedPrefix.content.includes("(norm 10 rawRoot 0).2 ≤ 1"));
 ck("accepted normalization high-port alternatives retained",R.seedPrefix.content.includes("root_normalization_data : ∀ b : Fin 2"));
 ck("accepted middle normalization port is computed",R.seedPrefix.content.includes("let b := (norm 10 M (norm 10 rawRoot 0).2).2"));
 ck("first-hit input retains ordinary canonical row",R.firsthitSource.content.includes("Canonical (orbit 196 t) d L"));
 ck("first-hit alternatives not deleted from evidence",R.firsthitSource.content.includes("def FinalCases")&&R.firsthitSource.content.includes("NonfullA")&&R.firsthitSource.content.includes("RemainingB"));
 ck("owner seam is explicitly interior",R.ownerReply.content.includes("at least40")&&R.ownerReply.content.includes("actual196 entry unresolved"));
 ck("D13 source remains pending scope evidence",R.D13Source.origin.status==="SOURCE_ONLY_NATIVE_PENDING");
 ck("Root owns new 8135 edge",R.question.content.includes("Root95 now owns the actual"));
 ck("explicit unresolved selector question retained",R.question.content.includes("Which current exact public statement")||R.question.content.includes("Which")&&R.question.content.includes("first-hit"));
 ck("no other worklane acquired",I.lookup.qualification.includes("Root95 owns actual8135"));
 ck("no native or original actions",Object.values(I.no_execution).every(x=>x===false));
 ck("First228 phase zero supplies the exact bounded premise",C.first228_call.includes("(N228Construction.first228_seams_bounded Q hFirst 0 (by decide))")&&C.interfaces["first228Target.first228_seams_bounded"].raw_type.includes("∀ t, t < 228 → ∀ v ∈ Q t, v ≤ 18"));
 ck("current status uncompiled",I.status==="SOURCE_AUTHORED_NATIVE_PENDING"&&C.status===I.status);
 return {schema:"p196-seed-actual-outer-columns-author-checks-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_PASS_NATIVE_PENDING":"STATIC_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:{full_endpoints:2,explicit_callers:[9,9],new_scalar_census:0,new_accepted_proof_execution:0,native_status:"UNCOMPILED",mathematical_credit:"new source composition only; no acceptance inferred"},source_origin:C.origin,source_pin:C.source_pin,audit_pin:C.audit_pin};
}