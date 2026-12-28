function reviewActualEarlierFourFringe(I,U) {
  const obs=[],whole=[];
  const note=(name,pass,detail)=>obs.push({name,pass:!!pass,detail});
  const body=r=>{const x=I.pool[I.roles[r]];if(!x)throw Error("Missing role "+r);return x.body;};
  const s=body("source"),a=body("audit"),p=body("parent_source"),c=body("core_source");
  const M=JSON.parse(body("map")),F=JSON.parse(body("first")),V=JSON.parse(body("construction")),H=JSON.parse(body("author_history")),A=JSON.parse(body("author_checks")),R=JSON.parse(body("independent_manual"));
  const endpoint="global_not_nine_three_nongrowing_zero_ten_earlier_fringe";
  const parent="global_not_nine_three_nongrowing_zero_ten_earlier_nongrowth";
  const core="child_ten_six_or_fifteen_four_nine_predecessor";
  const ns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFringe";
  const pns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNongrowth";
  const cns="P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor";
  const normal=x=>x.trim().replace(/\s+/g," ");
  function declaration(text,name){
    const token="theorem "+name,start=text.indexOf(token);
    if(start<0)throw Error("Missing theorem "+name);
    const delim=text.indexOf(" := by",start);
    if(delim<0)throw Error("Missing selected proof delimiter "+name);
    const type=text.slice(start+token.length,delim),sep=" :\n",headEnd=type.indexOf(sep);
    if(headEnd<0)throw Error("Missing public result delimiter "+name);
    const proofStart=delim+" := by".length,proofEnd=text.indexOf("\n#print axioms",proofStart);
    return {type,header:type.slice(0,headEnd),result:type.slice(headEnd+sep.length),proof:text.slice(proofStart,proofEnd<0?text.length:proofEnd)};
  }
  function firstAnd(x){
    let depth=0;
    for(let k=0;k<x.length;k++){
      if(x[k]==="(")depth++;
      if(x[k]===")")depth--;
      if(depth===0&&x[k]==="∧")return {first:x.slice(0,k).trim(),second:x.slice(k+1).trim()};
    }
    throw Error("No top-level first conjunction");
  }
  const D=declaration(s,endpoint),P=declaration(p,parent),C=declaration(c,core);
  const S=firstAnd(D.result),PS=firstAnd(P.result);
  for(const [sha,row]of Object.entries(I.pool)){
    const actual=U.rawIdentity(U.utf8Encode(row.body)),ok=actual.bytes===row.record.bytes&&actual.computed_git_blob===row.record.computed_git_blob&&actual.sha256===row.record.sha256&&actual.computed_git_blob===sha&&(row.record.git_blob===undefined||row.record.git_blob===sha);
    whole.push({sha,bytes:actual.bytes,pass:ok});
  }
  note("complete37-body custody",whole.length===37&&whole.every(x=>x.pass),whole);
  note("selected exact source/audit",I.roles.source==="45c8981b60b38eea20bc3c932d225f247854fa2b"&&I.roles.audit==="a9059570104793a70ef6b7adbaf52ad178e62085");
  note("one public theorem; no new helpers",(s.match(/^theorem /gm)||[]).length===1&&!/^private theorem /m.test(s));
  note("exact two imports",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNongrowth\nimport P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor");
  note("namespace and endpoint",s.includes("\nnamespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  const header="\n    (t ell W : Nat) (d e g : Nat → Nat)\n    (hCommon : CommonFrame t ell d)\n    (hK3 : K3NotNine t ell W d e g)";
  note("literal original8 header",D.header===header&&P.header===header);
  note("whole parent literal first conjunct",S.first.startsWith("(")&&S.first.endsWith(")")&&S.first.slice(1,-1).trim()===P.result.trim(),{retained_characters:P.result.trim().length});
  const transported=C.result.replace(/\bq\b/g,"(columnSum b K)").replace(/\bN\b/g,"K").replace(/nextColumns \(columnSum b K\) K 1/g,"columnSum a N 1");
  note("exact augmented existential symbols",normal(S.second)===normal(PS.second+" ∧ "+transported),"Whitespace layout alone is normalized; the entire previous consequent plus full core output is compared.");
  const ei=S.second.indexOf("∃ (a : Nat→Nat) (N : Nat),"),epi=PS.second.indexOf("∃ (a : Nat→Nat) (N : Nat),");
  if(ei<0||epi<0)throw Error("Missing SAME a/N existential");
  note("unchanged returned nine selector prefix",S.second.slice(0,ei)===PS.second.slice(0,epi)&&normal(S.second.slice(0,ei))===normal("∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L → columnSum g W 0=11 → carry (columnSum p L) L=0 → carry (T (columnSum p L) L) L=0 → carry (R (columnSum p L) L) L=0 → columnSum g W 1=0 → columnSum g W 2=10 →"));
  note("one exact parent full8 application",(D.proof.match(new RegExp(pns.replace(/\./g,"\\.")+"\\."+parent,"g"))||[]).length===1&&D.proof.includes("t ell W d e g hCommon hK3\n  refine ⟨hParent,?_⟩"));
  note("one exact parent continuation application",D.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  const getTuple=(prefix)=>{
    const at=D.proof.indexOf(prefix);if(at<0)throw Error("Missing tuple "+prefix);
    const end=D.proof.indexOf("⟩",at);return D.proof.slice(at+prefix.length,end).replace(/\s+/g,"").split(",");
  };
  const obtained=getTuple("obtain ⟨"),rebuilt=getTuple("refine ⟨a,N,");
  const allRebuilt=["a","N",...rebuilt];
  note("same88 names extracted/reconstructed",obtained.length===88&&JSON.stringify(obtained)===JSON.stringify(M.same_parent_names)&&allRebuilt.pop()==="?_"&&JSON.stringify(allRebuilt)===JSON.stringify(obtained),{names:obtained});
  note("SAME canonical clock fields retained",S.second.includes("Canonical (orbit 196 (t-7)) a N")&&S.second.includes("Canonical (orbit 196 (t-8)) b K")&&S.second.includes("nextWidth (columnSum b K) K=N ∧ K=N"));
  note("core K-width from retained29",D.proof.includes("have hK4 : 4≤K := Nat.le_trans (by decide : 4≤29) hK29"));
  note("map room uses N at all four indices",[0,1,2,3].every(k=>D.proof.includes("have h"+k+"N : "+k+"<N := Nat.lt_of_lt_of_le (by decide : "+k+"<4) hN4")));
  note("map domain remains i<N",S.second.includes("(∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i)")&&!D.proof.includes("rw [hKN]"));
  note("child output0 exact map composition",D.proof.includes("have hOut0 : nextColumns (columnSum b K) K 0=10 :=\n    (hBToA 0 h0N).trans hAZero"));
  note("child output1 retains both incoming phases",D.proof.includes("rcases hFringePhases with hSix | hFifteen")&&D.proof.includes("exact Or.inl ((hBToA 1 h1N).trans hSix.1)")&&D.proof.includes("exact Or.inr ((hBToA 1 h1N).trans hFifteen.1)"));
  note("child outputs2/3 exact map compositions",D.proof.includes("(hBToA 2 h2N).trans hATwo")&&D.proof.includes("(hBToA 3 h3N).trans hAThree"));
  note("exact one core full8 operand sequence",(D.proof.match(new RegExp(cns.replace(/\./g,"\\.")+"\\."+core,"g"))||[]).length===1&&D.proof.includes(cns+"."+core+"\n      (columnSum b K) K hB hK4 hOut0 hOut1 hOut2 hOut3"));
  const coreHeader="\n    (q : Nat→Nat) (N : Nat)\n    (hq : Admissible N q) (hN : 4≤N)\n    (h0 : nextColumns q N 0=10)\n    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)\n    (h2 : nextColumns q N 2=4)\n    (h3 : nextColumns q N 3=9)";
  note("imported core exact full8 interface",C.header===coreHeader&&I.roles.core_source==="f71be050ad85ae86cd8ed3e90b3bab352b75011f"&&I.roles.core_audit==="5cee12fd4df80b1a20f6598299cebaa2a36a0cf8","Only the interface is assessed here; the core algebra is not rerun.");
  note("only phase-selector rewrite",D.proof.trim().endsWith("simpa only [hBToA 1 h1N] using hFringe"));
  note("operand-map exact transferred conclusion",normal(M.actual_result)===normal(transported)&&normal(M.core_result)===normal(C.result));
  note("three full correlated rows retained",JSON.stringify(M.new_branch_rows)===JSON.stringify([[6,3,2,4,0,0,0,1],[15,7,12,4,1,0,1,0],[15,7,12,9,1,1,1,0]])&&M.columns.join(",")==="A1,B1,B2,B3,lowB3,lowB4,backB2,backB4");
  note("central conditional8/18 retained",S.second.includes("(columnSum p L j=7 → L=2*j+3 →\n            14≤j ∧ K=2*j+2 ∧")&&S.second.includes("columnSum b K j=8 ∧ carry (columnSum b K) j=1")&&S.second.includes("columnSum b K j=18 ∧ carry (columnSum b K) j=0")&&obtained[87]==="hMidB");
  note("no scalar/induction/representation replay in new proof",!/\b(?:omega|simp_all|native_decide|induction|Nat\.find|numeric196_width_bounds|representation_next|canonical_columns_agree|sorry|admit)\b/.test(D.proof));
  const e1=a.indexOf("\nexample\n")+"\nexample".length,ep1=a.indexOf(" := by",e1);
  const e2a=a.indexOf("\nexample ",ep1),e2=e2a+"\nexample".length,ep2=a.indexOf(" := by",e2);
  if(e1<7||ep1<0||e2a<0||ep2<0)throw Error("Audit declaration delimiters not held");
  const auditType1=a.slice(e1,ep1),auditType2=a.slice(e2,ep2),as=" :\n",ah=auditType2.indexOf(as);
  note("full8 imported audit complete literal type",auditType1===D.type);
  const appliedHeader=" (t ell W : Nat) (d e g : Nat → Nat)\n    (hCommon : CommonFrame t ell d)\n    (hK3 : K3NotNine t ell W d e g)\n    (p : Nat→Nat) (L : Nat)\n    (hHistory : EarlierHistory t W g p L)\n    (hEleven : columnSum g W 0=11)\n    (hcU : carry (columnSum p L) L=0)\n    (hcT : carry (T (columnSum p L) L) L=0)\n    (hcR : carry (R (columnSum p L) L) L=0)\n    (hZero : columnSum g W 1=0)\n    (hGTen : columnSum g W 2=10)";
  note("full17 imported audit exact binders",ah>=0&&auditType2.slice(0,ah)===appliedHeader);
  note("full17 imported audit whole augmented result",auditType2.slice(ah+as.length).trim()===S.second.slice(ei).trim());
  note("exact two audit applications",a.includes("exact "+endpoint+" t ell W d e g hCommon hK3")&&a.includes("exact ("+endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen")&&(a.match(/^example\b/gm)||[]).length===2);
  note("exact audit import and query",a.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFringe\n")&&a.includes("#print axioms "+ns+"."+endpoint+"\n")&&s.includes("#print axioms "+endpoint+"\n"));
  note("complete additive inverse2/2/2/3",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.complete_bodies===3&&Object.keys(V.pool).length===3);
  for(const pair of V.pairs){
    const before=V.pool[pair.before].body,after=V.pool[pair.after].body;
    const reconstructed=before.slice(0,pair.offset)+pair.inserted+before.slice(pair.offset+pair.removed.length);
    const reversed=after.slice(0,pair.offset)+pair.removed+after.slice(pair.offset+pair.inserted.length);
    note("inverse both directions "+pair.path,pair.offset===0&&pair.removed===""&&before===""&&pair.inserted===after&&reconstructed===after&&reversed===before&&U.rawIdentity(U.utf8Encode(after)).computed_git_blob===pair.after);
  }
  note("FirstComplete exact selected whole bodies",F.pool[F.roles.source].body===s&&F.pool[F.roles.audit].body===a&&F.roles.source===I.roles.source&&F.roles.audit===I.roles.audit);
  note("frozen pending annotations preserved",JSON.stringify(F.dependency_status_at_creation)===JSON.stringify(I.author_qualifications_unchanged)&&JSON.stringify(I.author_input_envelope.qualifications)===JSON.stringify(I.author_qualifications_unchanged));
  const LC=JSON.parse(body("late_core_author_review"));
  note("late parent41 closure exact source bound",I.roles.late_parent_peer_review==="a1c781bb6b19d1d7e1ff2394923c102e48cf400e"&&body("late_parent_peer_review").includes('"computed_git_blob": "f533593884cbf7bb54386294e8ebdafe278d4512"'));
  note("late core49 author closure exact source bound",I.roles.late_core_author_review==="ef3e4f1a9cad83326d2949f728d6ccf8b732952e"&&LC.selected.source.computed_git_blob===I.roles.core_source&&LC.source_comparison.total===49&&LC.source_comparison.failed===0);
  note("author39 outcome/history retained read-only",A.count===39&&A.passed===39&&A.invocation===1&&H.comparison.invocations===1&&H.source_corrections.length===0&&I.author39_replay===0);
  note("independent scope/provenance and manual review",R.topics.length===16&&R.counts.new_helpers===0&&R.counts.retained_names===88&&R.contribution_disclosure.includes("authorship")&&I.native===0&&I.core49_replay===0&&I.ancestor_replay===0);
  const failed=obs.filter(x=>!x.pass);
  return {schema:"p196.actual-earlier-fringe.independent433.observations.v1",status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_SOURCE_API_ONLY_UNCOMPILED",total:obs.length,passed:obs.length-failed.length,failed:failed.length,observations:obs,failed_observations:failed,whole_body_observations:whole.length,native:0,author39_replay:0,core49_replay:0,ancestor_replay:0,finite_model_replay:0};
}
