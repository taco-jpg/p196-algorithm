function runReview(I,H,P){
  const checks=[];
  const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const compact=t=>t.replace(/\s+/g,"");
  const balanced=t=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const ch of t){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)&&stack.pop()!==pairs[ch])return false;}return stack.length===0;};
  const S=I.source.content,A=I.audit.content,api=JSON.parse(I.api.content);
  const AI=JSON.parse(I.author_inputs.content),AR=JSON.parse(I.author_receipt.content);
  const DB=JSON.parse(I.author_documents["DONOR_BINDINGS.json"].content);
  const AC=JSON.parse(I.author_documents["AUTHOR_CHECKS.json"].content);
  const DIAG=JSON.parse(I.author_documents["NEW_SCALAR_DIAGNOSTIC.json"].content);
  const SR=JSON.parse(I.author_documents["SERIALIZED_REPRODUCTION.json"].content);
  const N=JSON.parse(I.actual_acceptance.content),donorModule="P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile";
  const accepted=N.accepted.find(x=>x.module===donorModule);
  const current=P.declarations(S),donor=P.declarations(I.actual_donor.content);
  const publics=current.filter(x=>!x.private),pub=publics.find(x=>x.name===I.endpoint);
  const auditExamples=P.auditExamples(A),example=auditExamples[0],args=P.explicitArguments(pub.raw_type);
  const map=Object.fromEntries(current.map(d=>[d.name,d])),oldMap=Object.fromEntries(donor.map(d=>[d.name,d]));
  const prefix="research/checkpoints/serotine95-nine-two-seven-even-third-incoming";
  const pair="35d656a14b3737ccf2567d30c172ff19bc78b245",docs="52272c65b56c5d0101b64f292d833c30bd048ed3",final="83c03ac726fd9fa6e645ccbbb8880ed8a66d0f47";
  const allFiles=[I.source,I.audit,I.api,I.author_argument,I.author_inputs,I.author_receipt,...Object.values(I.author_documents)];
  ck("fifteen actual candidate file versions",allFiles.length===15&&new Set(allFiles.map(x=>x.path)).size===15);
  for(const f of allFiles){
    ck("complete text pin: "+f.path,pinEq(H(f.content),f.pin));
    ck("actual Git blob binding: "+f.path,f.reported_git===H(f.content).git_blob);
  }
  for(const [role,f] of [["donor",I.actual_donor],["saved partial acceptance",I.actual_acceptance]]){
    ck("actual complete "+role+" text pin",pinEq(H(f.content),f.pin)&&f.reported_git===H(f.content).git_blob);
  }
  ck("paired source origin",I.source.commit===pair&&I.source.path===prefix+"/sources/NineTwoSevenEvenThirdIncomingProfile.lean.txt");
  ck("paired audit origin",I.audit.commit===pair&&I.audit.path===prefix+"/sources/ImportedAudit.lean.txt");
  ck("source fixed digest",H(S).bytes===11624&&H(S).git_blob==="25913ea8593cf150e4376871fcfaaa814469eb93"&&H(S).sha256==="4dbafd0ef0b03fdf1e634b33ae73e0f43d67ae3d18efb94627b4431f46c8373c");
  ck("audit fixed digest",H(A).bytes===1510&&H(A).git_blob==="3aa9950c13727247537b253b31acca165bf201b2"&&H(A).sha256==="68e547c6de50e8bc3c2310d499d0d3b7ad2f64805f1141995e1dfe43dde250ef");
  ck("single public declaration",publics.length===1&&pub.name===I.endpoint);
  ck("fourteen declarations with thirteen private",current.length===14&&current.filter(x=>x.private).length===13);
  ck("one imported audit example",auditExamples.length===1);
  ck("module and namespace",I.module==="P196.Actual196NongrowthAdjacency.NineTwoSevenEvenThirdIncomingProfile"&&S.includes("namespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
  ck("Foundation-only source import",eq(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
  ck("audit current module only",eq(A.split("\n").filter(x=>x.startsWith("import ")),["import "+I.module]));
  for(const text of [S,A]) ck("strict source settings "+(text===S?"source":"audit"),text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false")&&text.includes("set_option maxRecDepth 100000")&&text.includes("set_option maxHeartbeats 4000000")&&!/set_option\s+linter\./.test(text));
  ck("no introduced holes or bypass declarations",!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(S+A)&&!/^\s*(axiom|constant)\s+/m.test(S+A));
  ck("all declaration headers balanced",current.every(d=>balanced(d.raw_type)));
  ck("full public raw type balanced",balanced(pub.raw_type)&&balanced(example.raw_type));
  ck("raw source and literal audit exact",pub.raw_type===example.raw_type);
  ck("independently extracted raw input type",pub.raw_type===I.raw_type&&example.raw_type===I.raw_type);
  ck("trimmed type exact",pub.raw_type.trim()===I.trimmed_type);
  ck("raw and trimmed byte lengths",H(pub.raw_type).bytes===946&&H(pub.raw_type.trim()).bytes===940);
  ck("raw type fixed digest",H(pub.raw_type).sha256==="7e44144b0804a64ca6eec3668e8e044502b3a80ce963b1cf40113878147e1962");
  ck("trim type fixed digest",H(pub.raw_type.trim()).sha256==="587979ce03b3c4aaae25f928113259880e0dc5a148c3614947716c72cfc428d5");
  ck("thirteen ordered explicit callers",eq(args,["k","W","b","c","d","hk","hcanon","hW","hb","hc","h0","h1","h2"])&&eq(args,I.argument_order));
  ck("literal complete audit application",example.body.trim()==="by\n  exact "+I.full_endpoint+" "+args.join(" "));
  ck("source axiom-print request",S.includes("#print axioms "+I.endpoint+"\n"));
  ck("audit full endpoint axiom-print request",A.includes("#print axioms "+I.full_endpoint+"\n"));
  ck("API exact immutable roles",api.source.commit===pair&&api.audit.commit===pair&&api.source.path===I.source.path&&api.audit.path===I.audit.path&&pinEq(api.source,H(S))&&pinEq(api.audit,H(A)));
  ck("API module endpoint imports and full count",api.module===I.module&&eq(api.endpoints,[I.full_endpoint])&&eq(api.imports,["P196.Foundations.LychrelDigitSums"])&&api.explicit_argument_counts[I.full_endpoint]===13);
  for(const key of ["full_public_types","full_expanded_types"])ck("API "+key+" full exact map",eq(api[key],{[I.full_endpoint]:pub.raw_type.trim()}));
  for(const key of ["raw_public_types","raw_expanded_types"])ck("API "+key+" raw exact map",eq(api[key],{[I.full_endpoint]:pub.raw_type}));
  ck("API explicit raw audit flags and native pending",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true&&api.native_acceptance===false);
  ck("author input actual source and audit exact",AI.source===S&&AI.audit===A);
  ck("author embedded donor matches independent actual read",AI.donor===I.actual_donor.content);
  ck("author embedded partial acceptance matches independent actual read",AI.donor_acceptance===I.actual_acceptance.content);
  ck("donor original locator and full pin",DB.donor_source.commit===I.actual_donor.commit&&DB.donor_source.path===I.actual_donor.path&&pinEq(DB.donor_source,H(I.actual_donor.content)));
  ck("saved original acceptance locator and full pin",DB.saved_original_acceptance.commit===I.actual_acceptance.commit&&DB.saved_original_acceptance.path===I.actual_acceptance.path&&pinEq(DB.saved_original_acceptance,H(I.actual_acceptance.content)));
  ck("actual donor source origin fixed",I.actual_donor.commit==="9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b"&&I.actual_donor.path==="research/checkpoints/serotine95-nine-two-seven-affine-incoming/sources/NineTwoSevenAffineIncomingProfile.lean.txt");
  ck("actual donor fixed complete digest",H(I.actual_donor.content).bytes===11504&&H(I.actual_donor.content).sha256==="3e9b816f9487dcab95b818fca15214b5a2a03049600842714a3526883e9656f1");
  ck("actual partial acceptance origin fixed",I.actual_acceptance.commit==="450f25141581edfd19ae85f8cf8ecab2d7ba4333"&&I.actual_acceptance.path==="research/checkpoints/serotine95-affine-nine-consumers-native-gate/evidence/run-51936027442-1/ORIGINAL_ACCEPTANCE.json");
  ck("partial transcript authority retained",N.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&N.transcript_valid===true&&N.partial_acceptance_verified===true&&N.full_cohort_native_acceptance===false&&N.checks_passed===199&&N.checks_failed===0);
  ck("original identity exactly bound",N.identity.run_id===51936027442&&N.identity.job_id===160575642811&&N.identity.run_attempt===1&&N.identity.head==="028d7f33d54dfa66b25167f092179a0078dc57b0");
  ck("only donor accepted in saved result",N.accepted.length===1&&accepted.status==="STANDALONE_ACCEPTED_MODULE"&&eq(N.partition.accepted,[donorModule]));
  ck("later failed target remains failed",eq(N.partition.failed,["P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile"])&&N.partition.unattempted.length===4&&N.partition.incomplete_unaccepted.length===0);
  ck("accepted source binds actual complete donor",accepted.source_bytes===H(I.actual_donor.content).bytes&&accepted.source_sha256===H(I.actual_donor.content).sha256);
  ck("three accepted stage receipts remain actual",eq(accepted.stage_receipts.map(x=>x.name),["01-compile","01-replay","01-audit"])&&accepted.stage_receipts.every(x=>x.status==="PASS"&&/^[a-f0-9]{64}$/.test(x.sha256)));
  ck("accepted object metadata retained without byte access",accepted.object.bytes===1176080&&accepted.object.sha256==="4726a851ad805bdb9c558e4db17c676bae5977f7fc139ce8b96189df627c221a");
  ck("saved accepted declaration axioms are standard three",eq(accepted.observed_axioms[accepted.endpoints[0]].slice().sort(),["Classical.choice","Quot.sound","propext"]));
  ck("complete accepted record copied exactly",eq(DB.accepted_record,accepted));
  const reused=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","ng_0_0_9","growing_head_nine","same_canonical_columns","actual_predecessor","ng_two_seven_second","growing_nine_small_second_impossible"];
  ck("eleven declared accepted donors",eq(DB.literal_declarations.map(x=>x.name),reused)&&eq(I.literal_bindings.map(x=>x.name),reused));
  for(const name of reused){
    const now=map[name],old=oldMap[name],decl=DB.literal_declarations.find(x=>x.name===name),binding=I.literal_bindings.find(x=>x.name===name);
    ck("literal whole accepted declaration: "+name,now.whole===old.whole&&now.private&&old.private);
    ck("donor documented complete body: "+name,decl.body===old.whole.trimEnd()&&decl.body===now.whole.trimEnd()&&pinEq(decl,H(decl.body)));
    ck("independent complete binding: "+name,binding.whole_source===old.whole&&binding.whole_current===now.whole&&binding.whole_identical===true&&pinEq(binding.whole_pin,H(now.whole))&&pinEq(binding.trim_pin,H(now.whole.trimEnd())));
  }
  const oldPub=donor.find(x=>!x.private),oldType=compact(oldPub.raw_type),curType=compact(pub.raw_type);
  ck("accepted public fourth-premise gap preserved",oldType.includes("+5*c")&&oldType.includes("(h3:columnSumdW3=")&&!curType.includes("(h3:")&&curType.includes("+4*c"));
  ck("only new scalar, local composition and public wrapper differ",eq(current.filter(x=>!reused.includes(x.name)).map(x=>x.name),["ng_two_seven_even_third","nongrowing_even_third_profile",I.endpoint]));
  const scalar=map.ng_two_seven_even_third,local=map.nongrowing_even_third_profile;
  ck("new scalar complete premises",compact(scalar.raw_type).includes("(h:NgCellx1b(2+10*(1-b)+4*c)az)")&&compact(scalar.raw_type).includes("x=5+5*b+2*c∧a=b∧z=1"));
  ck("new scalar keeps all six cell conjuncts",scalar.body.includes("rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩"));
  ck("new scalar splits only current bits",scalar.body.includes("have hbCases : b = 0 ∨ b = 1")&&scalar.body.includes("have hcCases : c = 0 ∨ c = 1")&&scalar.body.includes("rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>"));
  ck("new scalar explicit Nat normalization before omega",scalar.body.includes("Nat.reduceAdd, Nat.reduceSub] at * <;> omega")&&!scalar.body.includes("subst "));
  ck("local profile uses three exact actual cells",compact(local.body).includes("ng_cellpL0009ha(byomega)hnghl0hh0h0")&&compact(local.body).includes("ng_cellpL101(2+5*b)ha(byomega)hnghl1hh1h1")&&compact(local.body).includes("ng_cellpL21b(2+10*(1-b)+4*c)ha(byomega)hnghl2hh2h2"));
  ck("local profile retains all nine correlated scalars",local.body.includes("exact ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩"));
  ck("current width-four reflection precedes predecessor",pub.body.indexOf("have hW5 : 5 ≤ W")<pub.body.indexOf("actual_predecessor k W d hk hcanon hW5")&&pub.body.includes("columnSum_symmetric d W 1")&&pub.body.includes("have hi : W-1-1 = 2")&&pub.body.includes("rw [hi,h1,h2] at hs"));
  ck("one SAME actual predecessor selection",(pub.body.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1&&pub.body.includes("obtain ⟨r,L,hprev,ha,hL,hstep,hcols⟩"));
  for(const [i,y] of [["0","9"],["1","2+5*b"],["2","2+10*(1-b)+4*c"]]) ck("current actual column join "+i,pub.body.includes("have ht"+i+" : nextColumns (columnSum r L) L "+i+" = "+y+" :=")&&pub.body.includes("(hcols "+i+" (by omega)).trans h"+i));
  ck("growing mode excluded through accepted helper",pub.body.includes("apply Decidable.byContradiction")&&pub.body.includes("have hg : carry (columnSum r L) L = 1 := by omega")&&pub.body.includes("exact growing_nine_small_second_impossible\n      (columnSum r L) L ha (by omega) hg ht0 hsmall"));
  ck("nongrowing local composition SAME arguments",pub.body.includes("nongrowing_even_third_profile (columnSum r L) L b c\n      ha hL hb hc hng ht0 ht1 ht2"));
  ck("nongrowth provides unchanged width without subst",pub.body.includes("have hwidth : L = W := by\n    simpa only [nextWidth,if_pos hng] using hstep")&&!/\bsubst\b/.test(pub.body));
  ck("typed width-five same center",pub.body.includes("have hL5 : L = 5 := hwidth.trans hw")&&pub.body.includes("have hcenter : columnSum r 5 2 = 5+5*b+2*c")&&pub.body.includes("change r 2 + r 2 = 5+5*b+2*c at hcenter"));
  ck("typed width-six same cut",pub.body.includes("have hL6 : L = 6 := hwidth.trans hw")&&pub.body.includes("have hsame : carry (columnSum r L) 3 = 1")&&pub.body.includes("simpa only [hL6,Nat.reduceSub] using hh3")&&pub.body.includes("exact hl3.symm.trans hsame"));
  ck("public lower width and overlap guards retained",pub.raw_type.includes("5 ≤ W ∧ (W = 5 → b = 1) ∧ (W = 6 → b = 1)")&&!pub.raw_type.includes("6 ≤ W")&&!pub.raw_type.includes("c = 0"));
  ck("full SAME eight-field output retained",pub.body.includes("refine ⟨hW5,hW5cut,hW6cut,r,?_,?_,?_,?_,?_,?_,?_,?_⟩")&&pub.raw_type.includes("Canonical (orbit 196 (k-1)) r W"));
  for(const name of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])ck("complete width transport "+name,pub.body.includes("· simpa only [hwidth] using "+name+"\n"));
  ck("all-column join beyond displayed cells",curType.includes("(∀i:Nat,i<W→nextColumns(columnSumrW)Wi=columnSumdWi)"));
  ck("complete prefix and low/reflected arrays",curType.includes("[4,11+2*b,5+5*b+2*c]")&&curType.includes("=[0,0,1,b]")&&curType.includes("=[0,1,b,1]"));
  ck("candidate author checks attributed without execution",AC.checks_passed===54&&AC.checks_failed===0&&AC.lean_compilation_verified===false&&AC.accepted_proofs_reexecuted===0);
  ck("once-only new diagnostic attributed without execution",DIAG.assignments===304&&DIAG.antecedents===4&&DIAG.failures.length===0&&DIAG.execution_count===1&&DIAG.native_proof===false&&DIAG.actual_orbit_occurrence===false);
  ck("author serialized input pin matches actual author input",pinEq(SR.inputs,H(I.author_inputs.content))&&SR.report_byte_exact===true&&SR.new_scalar_diagnostic_reexecuted===false);
  ck("author receipt actual source/docs metadata",eq(AR.source_pair,I.publication.pair_metadata)&&eq(AR.author_documents,I.publication.docs_metadata));
  ck("author receipt full source/audit binding",AR.source.commit===pair&&AR.audit.commit===pair&&pinEq(AR.source,H(S))&&pinEq(AR.audit,H(A)));
  ck("author receipt has fourteen nonrecursive reads",AR.complete_readbacks.length===14&&new Set(AR.complete_readbacks.map(x=>x.path)).size===14);
  for(const r of AR.complete_readbacks){const f=allFiles.find(x=>x.path===r.path);ck("author receipt versus independently read text: "+r.path,!!f&&r.complete===true&&r.exact===true&&pinEq(r,H(f.content)));}
  const pm=I.publication.pair_metadata,dm=I.publication.docs_metadata,fm=I.publication.final_metadata;
  ck("actual paired parent/tree",pm.sha===pair&&pm.tree.sha==="efc6fd3e22da7a1f0bc483c7a61582158607165d"&&eq(pm.parents.map(x=>x.sha),["8f890395e2d699a5a74602965b9b3e01ef4cfba3"]));
  ck("actual docs sole pair parent",dm.sha===docs&&eq(dm.parents.map(x=>x.sha),[pair]));
  ck("actual final sole docs parent/tree",fm.sha===final&&fm.tree.sha==="bb2f783ea29e967eb1563e26c2bbec021ce1233c"&&eq(fm.parents.map(x=>x.sha),[docs]));
  for(const [name,d,expected] of [
    ["pair",I.publication.pair_delta,[I.source.path,I.audit.path]],
    ["docs",I.publication.docs_delta,[I.api.path,I.author_argument.path,I.author_inputs.path,...Object.values(I.author_documents).map(x=>x.path)]],
    ["final",I.publication.final_delta,[I.author_receipt.path]]
  ])ck("actual exact "+name+" additions",d.ahead_by===1&&d.behind_by===0&&d.total_commits===1&&d.files.every(x=>x.status==="added")&&eq(d.files.map(x=>x.filename).sort(),expected.slice().sort()));
  ck("eighteen independently recorded manual findings",I.findings.length===18&&I.findings.every(x=>x.status==="PASS")&&new Set(I.findings.map(x=>x.id)).size===18);
  ck("reviewer/current author separation explicit",I.participation.authored_current_source===false&&I.participation.source_author==="Root95"&&I.participation.current_new_scalar_derivation_supplied_before_publication===false);
  ck("upstream authorship disclosed",I.participation.authored_upstream_EighteenFiveFour===true&&I.participation.accepted_donor_proofs_reused_without_reexecution===true);
  ck("all prohibited/replay operation counters remain zero",Object.values(I.operations).every(x=>x===0));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-r134-nine-even-third-independent-checks-v1",status:failed.length?"BLOCKED":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),manual_findings_count:I.findings.length,diagnostic_execution:false,accepted_proof_execution:false,native_execution:false,original_access:false};
}
