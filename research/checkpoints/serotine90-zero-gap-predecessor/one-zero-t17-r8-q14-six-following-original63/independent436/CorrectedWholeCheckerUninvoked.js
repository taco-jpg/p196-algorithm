function independentlyReviewQ14SixFollowing436(W,U){
  const checks=[],observed={};let caught=null;
  const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});return !!pass;};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const auth=(label,w,pin=null)=>{
    if(!w||typeof w.body!=="string"||!w.record)throw Error("Incomplete wrapper: "+label);
    const actual=hash(w.body);
    check("whole:"+label,actual.bytes===w.record.bytes&&actual.computed_git_blob===w.record.computed_git_blob&&actual.sha256===w.record.sha256,{expected:w.record,actual});
    if(pin)check("selected-pin:"+label,actual.computed_git_blob===pin,{expected:pin,actual:actual.computed_git_blob});
    return w.body;
  };
  try{
    check("input-schema",W.schema==="p196-root179-q14-six-following-independent436-complete-input-v1");
    const I=JSON.parse(auth("author-input",W.author_input,"7540cb8886d32e68af0cb5590ffdea6d6bcc30eb"));
    const J=JSON.parse(auth("author-index",W.author_index,"333b0b014a5f108bd59e01bd21c49b1d20fdf85f"));
    const AR=JSON.parse(auth("author-review",W.author_review,"bb5bf574d0534672d448f72e6cc3363104a89c66"));
    const H=JSON.parse(auth("author-history",W.author_history,"344c7c3a0a44a8a50abfe42731969eaf8a9ebeb5"));
    const Foc=JSON.parse(auth("author-focused-input",W.author_focused_input,"2e03a2e38edb091103cbf5753921a789f767c7f5"));
    const M=JSON.parse(auth("manual-review",W.manual_receipt));
    const PI=JSON.parse(auth("late-parent-peer-index",W.late_parent_peer.index,"3af0549cc0443b00def09e6758a3dd6d3f4c3b3e"));
    const PR=JSON.parse(auth("late-parent-peer-review",W.late_parent_peer.review,"7ddb0cca43bd000eb381103dc4b867fa7f8da772"));
    const RP=auth("raw-declaration-parser",W.raw_parser,"b0fd4806d162a471dda75f282e739c6cc24b5cb8");
    check("author-pool-count",Object.keys(I.pool).length===21);
    for(const [pin,w] of Object.entries(I.pool))auth("author-pool/"+pin,w,pin);
    for(const [role,pin] of Object.entries(I.roles))check("author-role:"+role,!!I.pool[pin]);
    const S=I.pool[I.roles.source].body,A=I.pool[I.roles.audit].body,P=I.pool[I.roles.parent_source].body;
    check("source-pin",I.roles.source==="f5fbd871690fefe153fa8faa616386beec809e4d");
    check("audit-pin",I.roles.audit==="48e69d8abf133fb93d3e5a1928e9f611f7b8c7fd");
    check("parent-pin",I.roles.parent_source==="495dd5566df48b70d81739fb22bfee60fa19615b");
    check("exact-utility",I.roles.utility==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
    const declaration=Function(I.pool[I.roles.declaration_parser].body+";return declaration;")();
    const raw=Function(RP+";return parseDH16Declaration;")();
    const lex=Function(I.pool[I.roles.lexical].body+";return q14ThreeLexical437;")()();
    const {norm,strip,split}=lex,n=s=>norm(strip(s));
    const noComment=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();
    const ep=I.selected.endpoint,mod=I.selected.module;
    const parentEP=[...P.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
    check("parent-single-public",parentEP.length===1);
    const d=declaration(S,ep),pd=declaration(P,parentEP[0]);
    const fq=mod+"."+ep,pfq=I.selected.parentModule+"."+parentEP[0];
    const top=split(d.result,"∧");
    check("single-public-source",[...S.matchAll(/^theorem (\w+)/gm)].length===1);
    check("source-import",S.match(/^import ([^\n]+)/m)?.[1]===I.selected.parentModule);
    check("audit-import",A.match(/^import ([^\n]+)/m)?.[1]===mod);
    check("no-placeholder-or-new-axiom",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(S));
    check("original-header",norm(d.header)===norm(pd.header));
    check("original-arity",d.args.length===63);
    check("original-argument-order",equal(d.args,pd.args)&&equal(d.args,I.selected.frame_arguments));
    check("whole-parent-two-conjuncts",top.length===2);
    check("whole-parent-retained",n(top[0])===n(pd.result));
    check("selected-header-metadata",norm(d.header)===norm(I.selected.original_header));
    check("selected-result-metadata",norm(d.result)===norm(I.selected.result));
    check("public-solver-absent",!/\b(?:omega|aesop|decide|simp_all)\b/.test(d.proof));
    check("one-parent-call",d.proof.split(pfq).length===2);
    const parentOperands=lex.call(d.proof,pfq,"refine ⟨hWhole");
    check("parent-call-ordered63",equal(parentOperands,d.args));
    check("whole-parent-first-constructor",d.proof.includes("refine ⟨hWhole, ?_⟩"));
    const arrows=split(top[1],"→");
    check("seven-returned-conditions",arrows.length===8&&I.selected.conditions.length===7);
    const conditionNames=["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK","hKSix"];
    check("returned-condition-order",equal(I.selected.conditions.map(x=>x.name),conditionNames));
    for(let k=0;k<7;k++)check("returned-type:"+conditionNames[k],n(arrows[k])===n(I.selected.conditions[k].type));
    check("returned-intro",norm(d.proof).includes("intro "+conditionNames.join(" ")));
    const groups=split(arrows.at(-1),"∧");
    check("fourteen-profile-groups",groups.length===14);
    for(let k=0;k<groups.length;k++)check("group-metadata:"+(k+1),n(groups[k])===n(I.selected.groups[k]));
    const expected=[
      "i+12≤L",
      "(d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6 ∧ a (i+11)=11 ∧ e (i+11)=9)",
      "(d (i+12)=11 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=9 ∧ e (i+12)=1 ∧ a (i+12)=9)",
      "(carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧ carry q (i+12)=1 ∧ carry s (i+12)=0 ∧ carry v (i+12)=1 ∧ carry e (i+12)=1 ∧ carry a (i+12)=1)",
      "(backCarry d (L+3) (i+12)=1 ∧ backCarry u (L+3) (i+12)=0 ∧ backCarry r (L+3) (i+12)=0 ∧ backCarry q (L+3) (i+12)=0 ∧ backCarry e (L+2) (i+12)=0 ∧ backCarry a (L+1) (i+12)=0)",
      "(carry d (i+13)=1 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0 ∧ carry q (i+13)=1 ∧ carry s (i+13)=0 ∧ carry v (i+13)=1 ∧ carry e (i+13)=0 ∧ carry a (i+13)=1)",
      "(backCarry d (L+3) (i+13)=0 ∧ backCarry u (L+3) (i+13)=0 ∧ backCarry r (L+3) (i+13)=1 ∧ backCarry q (L+3) (i+13)=0 ∧ backCarry a (L+1) (i+13)=0)",
      "(backCarry e (L+2) (i+13)≤1 ∧ backCarry v (L+4) (i+13)≤1)",
      "2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2",
      "v (i+11)=13+backCarry s (L+4) (i+12)"
    ];
    for(let k=0;k<expected.length;k++)check("independent-exact-group:"+(k+1),n(groups[k])===n(expected[k]));
    const svExpected="((backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0 ∧ v (i+12)=18 ∧ backCarry v (L+4) (i+12)=1 ∧ v (i+11)=13) ∨ (backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1 ∧ v (i+12)=9 ∧ backCarry v (L+4) (i+12)=0 ∧ backCarry v (L+4) (i+13)=0 ∧ v (i+11)=14))";
    check("both-SV-alternatives",n(groups[10])===n(svExpected));
    const guardM="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12)) (carry s (i+12)+backCarry s (L+4) (i+13)) (carry v (i+12)+backCarry v (L+4) (i+13))";
    for(const [j,rhs] of [[11,"backCarry s (L+4) (i+13)=1"],[12,"v (i+12)=9"]]){
      const z=split(groups[j],"↔");check("following-guard-iff:"+(j+1),z.length===2&&n(z[0])===n(guardM)&&n(z[1])===n(rhs));
    }
    const balances=split(groups[13],"∧");
    const exactBalances=[
      "e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)",
      "d (i+12)+10*carry e (i+13)=e (i+12)+10",
      "u (i+12)+10*(carry d (i+13)+1)=2*d (i+12)+backCarry d (L+3) (i+13)",
      "r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)",
      "q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)",
      "s (i+12)+10*carry q (i+13)=q (i+12)+10",
      "v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))= 2*s (i+12)+backCarry s (L+4) (i+13)"
    ];
    check("seven-exact-balances",balances.length===7);
    exactBalances.forEach((x,k)=>check("balance:"+["A","E","D","U","R","Q","S"][k],n(x)===n(balances[k])));
    const MP=JSON.parse(I.pool[I.roles.operand_map].body);
    check("map-whole-original-header",norm(MP.original_header)===norm(d.header));
    check("map-ordered-original63",MP.frame_arity===63&&equal(MP.frame_arguments,d.args));
    check("map-parent-whole-result",n(MP.parent.whole_result)===n(pd.result));
    check("map-parent-operands",equal(MP.parent.application_operands,parentOperands)&&MP.parent.invocations===1);
    check("map-profile-groups",MP.profile_groups.length===14&&MP.profile_groups.every((x,k)=>n(typeof x==="string"?x:x.type)===n(groups[k])));
    check("map-following-guard",MP.following_guard==="CONCLUSION_EQUIVALENCE_ONLY");
    check("map-no-strict-M-room",MP.strict_M_room==="NOT_ASSERTED");
    check("third-profile-projection",norm(d.proof).includes("have hProfile := hWhole.1.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
    check("unique-six-projection",norm(d.proof).includes("have hChosen := (hWhole.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.2.2 hKSix"));
    const noFourteen=declaration(I.pool[I.roles.no_fourteen_source].body,[...I.pool[I.roles.no_fourteen_source].body.matchAll(/^theorem (\w+)/gm)][0][1]);
    const third=declaration(I.pool[I.roles.third_source].body,[...I.pool[I.roles.third_source].body.matchAll(/^theorem (\w+)/gm)][0][1]);
    check("parent-projection-to-NoFourteen",n(split(pd.result,"∧")[0])===n(noFourteen.result));
    check("parent-projection-to-third",n(split(noFourteen.result,"∧")[0])===n(third.result));
    const pNew=split(split(pd.result,"∧")[1],"→").at(-1),pG=split(pNew,"∧");
    check("parent-unique-six-bundle",pG.length===2&&split(pG[1],"∧").length===3);
    check("parent-unique-six-type",n(split(pG[1],"∧")[2])===n("s (i+11)=6 → d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9"));
    const copied=I.selected.copied_names;
    check("ten-copy-inventory",copied.length===10&&MP.copied_declarations.length===10);
    for(const name of copied){
      const row=MP.copied_declarations.find(x=>x.name===name);
      const donor=I.pool[row.donor.computed_git_blob];
      const a=raw(S,name),b=raw(donor.body,name);
      check("literal-copy:"+name,a.declaration===b.declaration);
      check("copy-ledger:"+name,!!row&&row.body.trim()===a.declaration);
    }
    check("helper-inventory34",I.selected.new_helpers.length===34&&I.manual_helpers.length===34&&M.helper_assessments.length===34);
    const manualBy=Object.fromEntries(M.helper_assessments.map(x=>[x.name,x]));
    const helperRows=[];
    for(const name of I.selected.new_helpers){
      const h=raw(S,name),a=I.manual_helpers.find(x=>x.name===name);
      let count=0;for(const m of h.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g))count+=m[1].trim().split(/\s+/).length;
      check("helper-type:"+name,!!a&&norm(a.header)===norm(h.header)&&n(a.conclusion)===n(h.result));
      check("helper-Nat-bound:"+name,count>=1&&count<=5&&a.nat_values===count,{Nat_values:count});
      check("independent-helper-assessment:"+name,!!manualBy[name]&&manualBy[name].status==="VALID_SCALAR_IMPLICATION_BY_MANUAL_SOURCE_REVIEW");
      check("helper-used:"+name,new RegExp("\\b"+name+"\\b").test(d.proof));
      helperRows.push({name,nat_values:count,header:h.header,result:h.result,proof:h.proof,manual:manualBy[name]});
    }
    check("private-declaration-count",[...S.matchAll(/^private (?:theorem|def) (\w+)/gm)].length===44);
    const proofSites=[
      ["M-index-domains","⟨hMLe,hMPos,hM1,hM2,hM3,hM4,hMPred⟩"],
      ["E-current-and-previous-zero","have hBEK : backCarry e (L+2) (i+11)=0 := hE9.2.2.1.trans hDK"],
      ["E-following-zero","have hBEM : backCarry e (L+2) (i+12)=0 := hE9.2.2.2.trans hDK"],
      ["guardK-tail","have hTail := hGuardTail (Or.inl hKSix)"],
      ["A-low-case","hMPred,hLow.1,hLow.2.1,hLow.2.2"],
      ["A-high-case","hMPred,hHigh.1,hHigh.2.1,hHigh.2.2"],
      ["A-normalization","apply q14_no_fourteen_a_cancel (e (i+12)) (a (i+12))"],
      ["E-current-carry","hMPred,hE9.1,hE9.2.1,hBEK,hBEM"],
      ["Q-predecessor-current-and-backs","hMPred,hQK,hQIn.1,hQIn.2.1,hQIn.2.2"],
      ["E-positive-from-A","hAc.2.1 hAc.2.2.2.2.2.1 hAMap"],
      ["E9-D-window","using hDc.2.2.2.2.2.2.2.1"],
      ["D-window-current-low","using hDc.2.2.2.2.2.2.1"],
      ["S18-tail-contradiction","exact False.elim (q14_six_eighteen_conflict"],
      ["A-old-phase-selected","hAK hAPorts.2.1"],
      ["V18-free-next-bit","q14_six_v_eighteen (carry v (i+13))"],
      ["V9-guardK-tail","q14_six_v_nine (carry v (i+13))"],
      ["guard-iff-trans","have hGuardNine := hGuard.trans"],
      ["preserved-free-E-V-bits","⟨hEc.2.2.2.2.1,hVc.2.2.2.2.1⟩"],
      ["returned-all-seven-balances","⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩"]
    ];
    proofSites.forEach(([label,text])=>check("proof-site:"+label,norm(d.proof).includes(norm(text))));
    for(const [r,width,domain,adm] of [["a","L+1","hM1","ha"],["e","L+2","hM2","he"],["d","L+3","hM3","hd"],["u","L+3","hM3","hu"],["r","L+3","hM3","hr"],["q","L+3","hM3","hq"],["s","L+4","hM4","hs"],["v","L+4","hM4","hv"]])
      check("SAME-column-domain:"+r,norm(d.proof).includes("column_constraints "+r+" ("+width+") (i+12) "+adm+" "+domain));
    for(const [r,width,domain,adm,grow,map] of [["a","L+1","hM1","ha","hAG","hAE"],["e","L+2","hM2","he","hEG","hED"],["q","L+3","hM3","hq","hQG","hQS"]]){
      check("SAME-growing-width:"+r,norm(d.proof).includes("growing_balance "+r+" ("+width+") (i+12) "+adm+" hMPos "+domain+" "+grow));
      check("SAME-growing-map:"+r,norm(d.proof).includes("rw ["+map+" (i+12) "+domain+"] at h"));
    }
    check("no-F-column-at-M",!/\b(?:column_constraints|nongrowing_balance|growing_balance)\s+f\b/.test(d.proof));
    check("no-extra-M-room-or-guard-arg",!d.header.includes("i+12<L")&&!d.header.includes("i+12)"));
    const guardSource=I.pool[I.roles.guard].body;
    check("exact-double-nine-interface",guardSource.includes("DoubleLowGuard 9 s t ↔ s = 2 ∨ (s = 1 ∧ 1 ≤ t)"));
    check("guard-only-existing-lemma",raw(S,"q14_six_guard").proof.includes("rw [_root_.Direct196Nongrowth.double_guard_nine]"));
    const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index),auditRows=[];
    check("eight-full-imported-examples",starts.length===8);
    for(let k=0;k<starts.length;k++){
      const end=k+1<starts.length?starts[k+1]:A.indexOf("#print axioms",starts[k]);
      const seg=A.slice(starts[k],end).replace(/^example\b/,"theorem independent_example_"+k);
      const ex=declaration(seg,"independent_example_"+k);
      const headerExpected=d.header+(k?"\n"+I.selected.conditions.slice(0,k).map(x=>"("+x.name+" : "+x.type+")").join("\n"):"");
      check("audit-header:"+k,norm(ex.header)===norm(headerExpected));
      check("audit-arity:"+k,ex.args.length===63+k);
      check("audit-argument-order:"+k,equal(ex.args,[...d.args,...conditionNames.slice(0,k)]));
      const resultExpected=k?arrows.slice(k).join(" → "):d.result;
      check("audit-result:"+k,n(ex.result)===n(resultExpected));
      const proofExpected=k?"exact ("+fq+" "+d.args.join(" ")+").2 "+conditionNames.slice(0,k).join(" "):"exact "+fq+" "+d.args.join(" ");
      check("audit-proof:"+k,norm(ex.proof)===norm(proofExpected));
      auditRows.push({arity:63+k,header:ex.header,result:ex.result,proof:ex.proof});
    }
    const queries=[...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    check("single-public-axiom-query",equal(queries,[fq]));
    const Inv=JSON.parse(I.pool[I.roles.inverse].body),ivPool={};
    check("creation-counts",equal(Inv.counts,{pairs:2,stages:2,positions:2,complete_bodies:3}));
    Inv.pool.forEach((w,k)=>{auth("creation-body:"+k,w);ivPool[w.record.computed_git_blob]=w.body;});
    for(const pair of Inv.pairs){
      check("creation-absence:"+pair.id,pair.before_exists===false&&pair.after_exists===true&&ivPool[pair.before]==="");
      check("creation-selected:"+pair.id,pair.after===I.roles[pair.id]);
      check("creation-one-stage:"+pair.id,pair.stages.length===1&&pair.stages[0].spans.length===1);
      for(const stage of pair.stages){
        const before=ivPool[stage.before],after=ivPool[stage.after],span=stage.spans[0];
        const forward=before.slice(0,span.position)+span.insert+before.slice(span.position+span.remove.length);
        const backward=after.slice(0,span.position)+span.remove+after.slice(span.position+span.insert.length);
        check("creation-remove-exact:"+pair.id,before.slice(span.position,span.position+span.remove.length)===span.remove);
        check("creation-forward:"+pair.id,forward===after);
        check("creation-backward:"+pair.id,backward===before);
      }
      check("creation-restores-absence:"+pair.id,pair.inverse.restore_absence===true&&pair.inverse.restore_complete_before_body===true);
    }
    for(const [key,w] of Object.entries(H.first))auth("author-first/"+key,w);
    for(const [key,w] of Object.entries(H.correction))if(w&&typeof w==="object"&&typeof w.body==="string")auth("author-correction/"+key,w);
    const first=JSON.parse(H.first.result.body),focused=JSON.parse(H.correction.focused_result.body);
    check("author-first-preserved",first.status==="FAIL"&&first.count===410&&first.passed===407&&first.failed===3);
    check("author-three-failed-labels",equal(first.failures.map(x=>x.name),["manual-helper-review:q14_six_u_inlet","manual-helper-review:q14_six_small_low","manual-helper-review:q14_six_u_upper"]));
    check("author-focused3-preserved",focused.status==="PASS"&&focused.count===3&&focused.passed===3&&focused.failed===0);
    check("author-no-firstPASS-claim",H.closure.first_pass_claim===false&&J.source_comparison.first_pass_claim===false);
    check("author-corrected-main-uninvoked",H.correction.corrected_main.invocations===0&&H.closure.corrected_main_invocations===0);
    check("author-effective410-qualified",H.closure.effective_original_observations===410&&H.closure.whole_main_replays===0&&H.closure.unresolved.length===0);
    check("focused-exact-input",equal(Foc.original_input,W.author_input.record));
    check("focused-unchanged-source",Foc.source.body===S);
    check("focused-targets",equal(Foc.targets,["q14_six_u_inlet","q14_six_small_low","q14_six_u_upper"]));
    check("focused-preserved-result",Foc.original_checks.body===H.first.result.body);
    check("focused-input-pin",H.correction.focused_input.computed_git_blob===W.author_focused_input.record.computed_git_blob);
    const ci=JSON.parse(H.correction.inverse.body),cp={};
    ci.pool.forEach((w,k)=>{auth("author-correction-pool:"+k,w);cp[w.record.computed_git_blob]=w.body;});
    check("author-one-span-correction",equal(ci.counts,{pairs:1,stages:1,positions:1,complete_bodies:2}));
    for(const pair of ci.pairs)for(const st of pair.stages){
      const b=cp[st.before],a=cp[st.after],sp=st.spans[0];
      check("author-correction-forward",b.slice(0,sp.position)+sp.insert+b.slice(sp.position+sp.remove.length)===a);
      check("author-correction-backward",a.slice(0,sp.position)+sp.remove+a.slice(sp.position+sp.insert.length)===b);
    }
    check("external-parent342-selected",PR.selected.source.computed_git_blob===I.roles.parent_source&&PR.selected.audit.computed_git_blob===I.roles.parent_audit);
    check("external-parent342-review-link",PI.independent_review.computed_git_blob===W.late_parent_peer.review.record.computed_git_blob);
    check("creation-pending-annotation-preserved",I.late_dependency_qualification.includes("peer is pending")&&W.late_parent_peer.qualification==="EXTERNAL_LATE_CLOSURE_NO_AUTHOR_REWRITE");
    check("manual-count34-and18",M.helper_assessments.length===34&&M.topics.length===18);
    check("manual-no-native-or-replay",M.operations.lean===0&&M.operations.native===0&&M.operations.author_gate_replay===0&&M.operations.ancestor_gate_replay===0);
    check("independence-disclosure",M.independence_disclosure.length===3);
    check("author-index-selected",J.selected.source.computed_git_blob===I.roles.source&&J.selected.audit.computed_git_blob===I.roles.audit);
    check("author-review-selected",AR.selected.source.computed_git_blob===I.roles.source&&AR.selected.audit.computed_git_blob===I.roles.audit);
    Object.assign(observed,{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record,whole_original_header:d.header,original_arguments:d.args,whole_public_result:d.result,whole_public_proof:d.proof,new_consequence:top[1],profile_groups:groups,helpers:helperRows,audits:auditRows,creation_counts:Inv.counts,author_comparison_qualification:H.closure,manual_topics:M.topics,operations:{lean:0,native:0,finite_search:0,author_gate_replay:0,ancestor_gate_replay:0}});
  }catch(error){caught={name:error?.name||"Error",message:String(error?.message||error),stack:String(error?.stack||"")};}
  const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
  return {schema:"p196-root179-q14-six-following-independent436-source-comparison-v1",status:caught?"ERROR":failed?"FAIL":"PASS",count:checks.length,passed,failed,failures:checks.filter(x=>!x.pass),checks,observed,error:caught,prefix_observations_returned:true,source_only:true,selected_source_edits:0,selected_audit_edits:0};
}
