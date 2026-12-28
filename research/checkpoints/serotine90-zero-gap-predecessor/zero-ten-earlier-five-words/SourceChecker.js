function checkEarlierFiveWords(I,U){
  const observations=[],note=(name,pass,detail)=>observations.push({name,pass:!!pass,detail});
  const body=r=>I.pool[I.roles[r]].body;
  const s=body("source"),a=body("audit"),p=body("parent_source");
  const M=JSON.parse(body("map")),R=JSON.parse(body("manual")),F=JSON.parse(body("first")),V=JSON.parse(body("inverse")),C=I.construction;
  const name="global_not_nine_three_nongrowing_zero_ten_earlier_five_words",pn="global_not_nine_three_nongrowing_zero_ten_earlier_nine_strip";
  const ns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords",pns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNineStrip";
  const norm=x=>x.trim().replace(/\s+/g," ");
  function decl(x,n){
    const token="theorem "+n,start=x.indexOf(token),proofAt=x.indexOf(" := by",start);
    if(start<0||proofAt<0)throw Error("Missing declaration "+n);
    const type=x.slice(start+token.length,proofAt),sep=" :\n",at=type.indexOf(sep),ps=proofAt+" := by".length;
    const next=x.slice(ps).search(/\n(?:private theorem |theorem |#print |end )/);
    return {type,header:type.slice(0,at),result:type.slice(at+sep.length),proof:x.slice(ps,next<0?x.length:ps+next)};
  }
  function firstAnd(x){
    let n=0;for(let k=0;k<x.length;k++){if(x[k]==="(")n++;if(x[k]===")")n--;if(n===0&&x[k]==="∧")return {first:x.slice(0,k).trim(),second:x.slice(k+1).trim()};}
    throw Error("No first conjunction");
  }
  const D=decl(s,name),P=decl(p,pn),S=firstAnd(D.result),PS=firstAnd(P.result);
  const identities=Object.entries(I.pool).map(([sha,row])=>{
    const x=U.rawIdentity(U.utf8Encode(row.body));
    return {sha,bytes:x.bytes,pass:x.bytes===row.record.bytes&&x.computed_git_blob===row.record.computed_git_blob&&x.sha256===row.record.sha256&&x.computed_git_blob===sha};
  });
  note("whole19-body identities",identities.length===19&&identities.every(x=>x.pass),identities);
  note("exact selected pair",I.roles.source==="5737d29aa8bae178825021800fe432294ac894fb"&&I.roles.audit==="65ca86aa722fd771e595fd6701a76a13ee406f76");
  note("only selected parent import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNineStrip");
  note("namespace and endpoint",s.includes("namespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  const header="\n    (t ell W : Nat) (d e g : Nat → Nat)\n    (hCommon : CommonFrame t ell d)\n    (hK3 : K3NotNine t ell W d e g)";
  note("literal original8",D.header===header&&P.header===header&&C.public_binders===header);
  note("whole parent literal first conjunct",S.first.startsWith("(")&&S.first.endsWith(")")&&S.first.slice(1,-1).trim()===P.result.trim(),{characters:P.result.trim().length});
  note("whole SAME97 consequent retained",norm(S.second)===norm(PS.second+" ∧ "+C.new_condition));
  note("no new original caller inputs",D.header===P.header&&M.public8.join(" ")==="t ell W d e g hCommon hK3"&&M.returned9.join(" ")==="p L hHistory hEleven hcU hcT hcR hZero hGTen");
  note("one exact parent application",(D.proof.match(new RegExp(pns.replace(/\./g,"\\.")+"\\."+pn,"g"))||[]).length===1&&D.proof.includes("t ell W d e g hCommon hK3\n  refine ⟨hParent,?_⟩"));
  note("one parent continuation call",D.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  function tuple(prefix){const start=D.proof.indexOf(prefix),end=D.proof.indexOf("⟩",start);if(start<0||end<0)throw Error("Missing tuple");return D.proof.slice(start+prefix.length,end).replace(/\s+/g,"").split(",");}
  const old=tuple("obtain ⟨"),rebuild=["a","N",...tuple("refine ⟨a,N,")];
  note("same97 names reconstructed",old.length===97&&JSON.stringify(old)===JSON.stringify(C.retained_names)&&JSON.stringify(old)===JSON.stringify(M.retained_names)&&rebuild.pop()==="?_"&&JSON.stringify(rebuild)===JSON.stringify(old));
  note("both inherited strip/neighbor fields retained",old.slice(-2).join(",")==="hBNineStrip,hBCenterNeighbors"&&old.includes("hMidB")&&old.includes("hBFringeRows"));
  note("only existing midpoint conditions selected",D.proof.includes("intro hSeven hMinimal\n  have hj14 : 14≤j := (hMidB hSeven hMinimal).1")&&C.new_condition.startsWith("(columnSum p L j=7 → L=2*j+3 →"));
  note("index4 room derived internally",D.proof.includes("have hFourBefore : 4<j := Nat.lt_of_lt_of_le (by decide : 4<14) hj14"));
  note("exact one strip4 application",(D.proof.match(/hBNineStrip 4/g)||[]).length===1&&D.proof.includes("hBNineStrip 4 (by decide : 3≤4) hFourBefore"));
  note("parent strip exact inlet",PS.second.includes("∀ k, 3≤k → k<j →\n        carry (columnSum b K) k+backCarry (columnSum b K) K (k+1)=1")&&PS.second.includes("(columnSum b K) k=9 ∧ carry (columnSum b K) (k+1)=carry (columnSum b K) k"));
  const helperTypes={
    five_zero_one:" (x c b : Nat)\n    (h : 0+b=1 ∧\n      ((x=4 ∧ c=0 ∧ 1=0) ∨\n       (x=9 ∧ c=0 ∧ 1=b) ∨\n       (x=14 ∧ c=1 ∧ 1=1))) :\n    (x=9 ∧ c=0 ∧ b=1) ∨ (x=14 ∧ c=1 ∧ b=1)",
    five_zero_zero:" (x c b : Nat)\n    (h : 0+b=1 ∧\n      ((x=4 ∧ c=0 ∧ 0=0) ∨\n       (x=9 ∧ c=0 ∧ 0=b) ∨\n       (x=14 ∧ c=1 ∧ 0=1))) :\n    x=4 ∧ c=0 ∧ b=1",
    five_one_zero:" (x c b : Nat)\n    (h : 1+b=1 ∧\n      ((x=4 ∧ c=0 ∧ 0=0) ∨\n       (x=9 ∧ c=1 ∧ 0=b) ∨\n       (x=14 ∧ c=1 ∧ 0=1))) :\n    (x=4 ∧ c=0 ∧ b=0) ∨ (x=9 ∧ c=1 ∧ b=0)"
  };
  for(const [n,t]of Object.entries(helperTypes))note("exact three-Nat implication "+n,decl(s,n).type===t&&decl(s,n).proof.trim()==="omega");
  note("three actual phase selections",D.proof.includes("rcases hBFringeRows with")&&(D.proof.match(/⟨_,hBOne,hBTwo,hBThree,_,hLowFour,_,hBackFour⟩/g)||[]).length===3&&(D.proof.match(/simpa only \[hLowFour,hBackFour\] using hAtFour/g)||[]).length===3);
  note("exact helper operands",Object.keys(helperTypes).every(n=>new RegExp(n+" \\(columnSum b K 4\\)\\n\\s+\\(carry \\(columnSum b K\\) 5\\) \\(backCarry \\(columnSum b K\\) K 5\\)").test(D.proof)));

  const words=[
    {coefficients:[5,3,2,4,9],low5:0,back5:1},
    {coefficients:[5,3,2,4,14],low5:1,back5:1},
    {coefficients:[5,7,12,4,4],low5:0,back5:1},
    {coefficients:[5,7,12,9,4],low5:0,back5:0},
    {coefficients:[5,7,12,9,9],low5:1,back5:0}
  ];
  note("exact five words and next-carry pairs",
    JSON.stringify(C.words)===JSON.stringify(words)&&JSON.stringify(M.words)===JSON.stringify(words)&&JSON.stringify(R.words)===JSON.stringify(words));
  for(let k=0;k<words.length;k++){
    const w=words[k];
    const formula=w.coefficients.map((x,i)=>"columnSum b K "+i+"="+x).join(" ∧ ")+
      " ∧ carry (columnSum b K) 5="+w.low5+" ∧ backCarry (columnSum b K) K 5="+w.back5;
    note("complete word"+(k+1)+" conclusion",norm(C.new_condition).includes(formula));
  }
  note("five explicit constructor leaves",
    (D.proof.match(/⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩/g)||[]).length===5&&
    D.proof.includes("Or.inr (Or.inr (Or.inr (Or.inr ⟨"));
  note("public proof has no scalar or research replay",
    !/\b(?:omega|induction|native_decide|Nat\.find|wordPrefix|PrefixInverse|nongrowing_output_nine_inverse|sorry|admit)\b/.test(D.proof));
  note("three helpers and13 manual topics",
    (s.match(/^private theorem /gm)||[]).length===3&&R.helper_assessments.length===3&&
    R.helper_assessments.every(x=>x.nat_values===3)&&R.topics.length===13);
  const e1=a.indexOf("\nexample\n")+"\nexample".length,ep1=a.indexOf(" := by",e1);
  const e2=a.indexOf("\nexample ",ep1)+"\nexample".length,ep2=a.indexOf(" := by",e2);
  if(e1<7||e2<7||ep1<0||ep2<0)throw Error("Missing imported audit");
  const a1=a.slice(e1,ep1),a2=a.slice(e2,ep2),sep=" :\n",a2h=a2.indexOf(sep),
        exist=S.second.indexOf("∃ (a : Nat→Nat) (N : Nat),");
  note("full8 audit literal",a1===D.type);
  note("full17 audit binders literal",a2.slice(0,a2h)===C.applied_binders&&a2.slice(0,a2h)===M.applied_binders);
  note("full17 complete returned result",exist>=0&&a2.slice(a2h+sep.length).trim()===S.second.slice(exist).trim());
  note("full audit exact two applications",
    a.includes("exact "+name+" t ell W d e g hCommon hK3")&&
    a.includes("exact ("+name+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  note("imported audit and public axiom queries",
    a.startsWith("import P196."+ns+"\n")&&
    a.includes("#print axioms "+ns+"."+name)&&s.includes("#print axioms "+ns+"."+name));
  note("first complete unchanged selected pair",
    F.source.body===s&&F.audit.body===a&&F.source.record.computed_git_blob===I.roles.source&&
    F.audit.record.computed_git_blob===I.roles.audit);
  note("exact additive inverse counts",
    V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===3&&
    V.pairs.length===2&&Object.keys(V.pool).length===3);
  for(const pair of V.pairs){
    const before=V.pool[pair.before].body,after=V.pool[pair.after].body;
    note("inverse both directions "+pair.path,
      pair.offset===0&&pair.removed===""&&before===""&&pair.inserted===after&&
      before+pair.inserted===after&&after.slice(pair.inserted.length)===before&&
      U.rawIdentity(U.utf8Encode(after)).computed_git_blob===pair.after);
  }
  note("source-only boundaries and no caller additions",
    I.native===0&&I.finite_enumeration===0&&I.ancestor_replay===0&&
    M.additional_caller_premises.length===0&&M.rank_dependency===false&&F.new_caller_assumptions.length===0);
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.zero-ten-earlier-five-words.source-observations.v1",
    status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_SOURCE_ONLY_UNCOMPILED",
    total:observations.length,passed:observations.length-failed.length,failed:failed.length,
    observations,failed_observations:failed,whole_body_observations:identities.length,
    native:0,finite_enumeration:0,ancestor_replay:0};
}
