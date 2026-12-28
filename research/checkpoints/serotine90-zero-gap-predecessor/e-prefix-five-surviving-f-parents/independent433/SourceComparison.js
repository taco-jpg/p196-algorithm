function reviewFiveSurvivingFParents(I,U){
  const observations=[];
  const get=(role)=>I.pool[I.roles[role]].body;
  const req=(ok,msg)=>{if(!ok)throw new Error(msg);};
  const norm=(s)=>s.replace(/\s+/g,"");
  const observe=(id,topic,fn)=>{try{fn();observations.push({id,topic,pass:true});}catch(e){observations.push({id,topic,pass:false,error:String(e.message||e)});}};
  const decl=(s,marker)=>{
    const start=s.indexOf(marker);req(start>=0,"missing declaration "+marker);
    const bodyAt=s.indexOf(":=",start);req(bodyAt>=0,"missing proof delimiter "+marker);
    const text=s.slice(start+marker.length,bodyAt).trim();
    let depth=0,colon=-1;
    for(let i=0;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){colon=i;break;}}
    req(colon>=0,"missing top-level type colon");
    return{header:text.slice(0,colon).trim(),result:text.slice(colon+1).trim(),proof:s.slice(bodyAt)};
  };
  const outerFirst=(r)=>{req(r[0]==="(","missing first conjunct outer parenthesis");let d=0;
    for(let i=0;i<r.length;i++){if(r[i]==="(")d++;if(r[i]===")"){d--;if(d===0)return{first:r.slice(1,i),rest:r.slice(i+1).trim()};}}
    throw new Error("unclosed first conjunct");};
  const source=get("source"),audit=get("audit"),oldS=get("old_source"),oldA=get("old_audit");
  const pd=decl(get("parent_source"),"theorem e_prefix_forces_growing_predecessor");
  const sd=decl(source,"theorem e_prefix_five_surviving_f_parents");
  const ad=decl(audit,"example");
  observe("01","Complete byte custody and frozen histories",()=>{
    for(const [sha,v] of Object.entries(I.pool)){const got=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(got,v.record,sha);req(got.computed_git_blob===sha,"pool key "+sha);}
    req(JSON.parse(get("author_checks")).summary.passed===8,"original author8 missing");
    req(JSON.parse(get("finding")).history.independent_checker_invocations===0,"finding chronology");
    req(I.history.original_selected_pair_preserved===true,"old pair history");
  });
  observe("02","Exactly two namespace insertions with literal theorem and audit preservation",()=>{
    const before="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization";
    const after="open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization";
    req(oldS.replace(before,after)===source,"source delta is not the one requested insertion");
    req(oldA.replace(before,after)===audit,"audit delta is not the one requested insertion");
    req(norm(decl(oldS,"theorem e_prefix_five_surviving_f_parents").header)===norm(sd.header),"header changed");
    req(decl(oldS,"theorem e_prefix_five_surviving_f_parents").result===sd.result,"result changed");
    req(decl(oldS,"theorem e_prefix_five_surviving_f_parents").proof===sd.proof,"proof changed");
    req(get("foundation").includes("namespace DecimalZeroGap")&&get("foundation").includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"),"exact provider missing");
  });
  observe("03","Full12 caller and whole literal parent as first conjunct",()=>{
    req(norm(sd.header)===norm(pd.header.replace("(ht : 2 ≤ t)","(ht : 11 ≤ t)")),"caller differs beyond explicit age");
    const f=outerFirst(sd.result);
    req(norm(f.first)===norm(pd.result),"whole parent result missing");
    req(f.rest.startsWith("∧"),"additional conjunct missing");
    req(norm(source).includes(norm("P196.Direct196Nongrowth.EPrefixForcedGrowing.e_prefix_forces_growing_predecessor n t hn hTime.1 f e M L hf he hL hWord")),"parent operands");
    req((source.match(/EPrefixForcedGrowing\.e_prefix_forces_growing_predecessor/g)||[]).length===1,"parent call count");
  });
  observe("04","Exact predecessor age, width and full8 certificate application",()=>{
    req(norm(source).includes(norm("private theorem preceding_age (t : Nat) (ht : 11 ≤ t) : 2 ≤ t ∧ 10 ≤ t - 1 := by omega")),"one-Nat helper");
    req(norm(source).includes(norm("have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8")),"inherited width");
    req(norm(source).includes(norm("FSixteenHighTailRankCertificate.numeric_after_ten_no_high_tail n (t - 1) hn hTime.2 f M hf hM5")),"same F certificate operands");
    req((source.match(/FSixteenHighTailRankCertificate\.numeric_after_ten_no_high_tail/g)||[]).length===1,"certificate call count");
    req(norm(get("rank_source")).includes(norm("theorem numeric_after_ten_no_high_tail (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ highTailRoots)")),"certificate full8 API");
  });
  observe("05","Five correlated cases and exact three forbidden memberships",()=>{
    const s=norm(source),r=norm(sd.result);
    req(s.includes(norm("⟨hM8, _, _, _, hF0, hF2, hF3, _, _, _, _, _, _, _, hFirst, hFourth⟩")),"16 projections");
    req(s.includes(norm("exact Or.inl ⟨hSeven, hFourth⟩")),"all seven-phase fourth cases");
    req(s.includes(norm("refine Or.inr ⟨hSixteen, ?_⟩")),"sixteen phase preservation");
    req(s.includes(norm("· exact hNine")),"nine result missing");
    for(const [branch,value]of[["hEight",18],["hFour",14],["hSix",16]]){
      req(s.includes(norm("rw [hF0, hSixteen.1, hF2, hF3, "+branch+".2.1]")),"wrong fifth projection "+branch);
      req(r.includes(norm("columnSum f M) 4 = "+value)),"missing seven phase "+value);
    }
    const roots="[[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]";
    req(norm(get("rank_source")).includes(norm("def highTailRoots : List Word := "+roots)),"literal root order");
    req((s.match(/\[\[12,16,4,9,18\],\[12,16,4,9,14\],\[12,16,4,9,16\]\]/g)||[]).length===3,"three membership goals");
    req(r.includes(norm("columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧ backCarry (columnSum f M) M 5 = 1")),"surviving correlated fifth ports");
    const pp=get("prefix_provider");
    req(norm(pp).includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")),"wordPrefix definition");
    req(norm(pp).includes(norm("| n + 1 => q start :: segment q (start + 1) n")),"segment recursion");
  });
  observe("06","Complete imported full12 audit and public proof discipline",()=>{
    req(norm(ad.header)===norm(sd.header)&&norm(ad.result)===norm(sd.result),"full imported type differs");
    req(norm(audit).includes(norm(":= e_prefix_five_surviving_f_parents n t hn ht f e M L hf he hL hWord")),"audit operands");
    req(audit.includes("#print axioms P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents.e_prefix_five_surviving_f_parents"),"axiom query");
    const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    req(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(clean),"forbidden proof operation");
    req(!/^\s*(?:axiom|constant)\b/m.test(clean),"new axiom");
    req(!/\bomega\b/.test(sd.proof),"public solver");
    req((clean.match(/^private theorem /gm)||[]).length===1,"private helper count");
  });
  observe("07","Complete exact creation and two-span repair reversibility",()=>{
    const apply=(body,spans)=>{let out=body;for(const sp of spans){req(out.slice(sp.position,sp.position+sp.delete_text.length)===sp.delete_text,"deleted span mismatch");out=out.slice(0,sp.position)+sp.insert_text+out.slice(sp.position+sp.delete_text.length);}return out;};
    for(const role of["creation_inverse","repair_inverse"]){
      const V=JSON.parse(get(role));req(V.pairs.length===2,"pair count "+role);
      for(const p of V.pairs){let cur=V.pool[p.initial].body;
        for(const st of p.stages){req(cur===V.pool[st.before].body,"stage before");const next=apply(cur,st.forward);req(next===V.pool[st.after].body,"forward image");req(apply(next,st.reverse)===cur,"reverse image");cur=next;}
        req(cur===V.pool[p.final].body,"final image");
      }
    }
  });
  observe("08","Both exact dependency peer joins and source-only scope",()=>{
    const p=JSON.parse(get("parent_peer_review")),r=JSON.parse(get("certificate_peer_review"));
    req(JSON.stringify(p).includes(I.roles.parent_source),"parent selected source join");
    req(JSON.stringify(r).includes(I.roles.rank_source),"certificate selected source join");
    req(I.dependency_status.parent_peer==="CLOSED_SOURCE_ONLY"&&I.dependency_status.certificate_peer==="CLOSED_SOURCE_ONLY","late closure status");
    req(I.operations.native===0&&I.operations.rank_computation===0&&I.operations.ancestor_replay===0&&I.operations.author_replay===0,"scope counters");
    req(I.history.frozen_pending_annotations_preserved===true,"pending-at-freeze history");
  });
  return{schema:"p196.independent-five-survivor-observations.v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"REVIEW_OBSERVATIONS_WITH_FAILURES",observations,summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},operations:{independent_source_comparison:1,author_replay:0,ancestor_replay:0,native:0,lean:0,inverse_relation_evaluation:0,rank_computation:0},qualification:"Static selected-source and custody observations only. No Lean, certificate row, prefix inverse, rank, model or old checker is executed."};
}
