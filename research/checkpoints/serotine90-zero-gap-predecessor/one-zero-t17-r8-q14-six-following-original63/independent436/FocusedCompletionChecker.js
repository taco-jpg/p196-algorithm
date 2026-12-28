function completeQ14SixFollowingReview436(F,U){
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
  const W=JSON.parse(auth("bound-original-complete-input",F.original_input,"78622f3f461a0edb76ef4e61cdb1129b4161c624"));
  const priorOutcome=JSON.parse(auth("bound-first-outcome",F.first_result,"0b88b73600b4df0fae99eee486a4e304ec981680"));
  check("first-ERROR-and-prefix-retained",priorOutcome.status==="ERROR"&&priorOutcome.count===166&&priorOutcome.passed===163&&priorOutcome.failed===3&&priorOutcome.prefix_observations_returned===true);
  const priorPassed=new Set(priorOutcome.checks.filter(x=>x.pass).map(x=>x.name));
  const I=JSON.parse(W.author_input.body),J=JSON.parse(W.author_index.body),AR=JSON.parse(W.author_review.body),H=JSON.parse(W.author_history.body);
  const Foc=JSON.parse(W.author_focused_input.body),M=JSON.parse(W.manual_receipt.body);
  const PI=JSON.parse(W.late_parent_peer.index.body),PR=JSON.parse(W.late_parent_peer.review.body);
  const declaration=Function(I.pool[I.roles.declaration_parser].body+";return declaration;")();
  const raw=Function(W.raw_parser.body+";return parseDH16Declaration;")();
  const lex=Function(I.pool[I.roles.lexical].body+";return q14ThreeLexical437;")()();
  const {norm,strip,split}=lex,n=s=>norm(strip(s));
  const noComment=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();
  const S=I.pool[I.roles.source].body,A=I.pool[I.roles.audit].body,P=I.pool[I.roles.parent_source].body;
  const ep=I.selected.endpoint,mod=I.selected.module,fq=mod+"."+ep;
  const d=declaration(S,ep),top=split(d.result,"∧"),arrows=split(top[1],"→"),groups=split(arrows.at(-1),"∧");
  const conditionNames=["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK","hKSix"];
  const MP=JSON.parse(I.pool[I.roles.operand_map].body);
  check("balance:S",n(split(groups[13],"∧")[6])===n("v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))= 2*s (i+12)+backCarry s (L+4) (i+13)"));
    const copied=I.selected.copied_names;
    // ten-copy-inventory is a retained first-invocation PASS.
    for(const name of copied){
      const row=MP.copied_declarations.find(x=>x.name===name);
      const donor=I.pool[row.donor.computed_git_blob];
      const a=raw(S,name),b=raw(donor.body,name);
      if(!priorPassed.has("literal-copy:"+name)) check("literal-copy:"+name,a.declaration===b.declaration);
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
 return {schema:"p196-root179-q14-six-following-independent436-focused-completion-v1",status:caught?"ERROR":failed?"FAIL":"PASS",count:checks.length,passed,failed,failures:checks.filter(x=>!x.pass),checks,observed,error:caught,prefix_observations_returned:true,scope:"Three failed predicates plus the previously unexecuted tail only; 163 first PASS observations remain retained and are not rerun.",first_result:F.first_result.record,source_only:true,corrected_whole_invocations:0,selected_source_edits:0,selected_audit_edits:0};
}
