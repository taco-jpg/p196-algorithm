function checkChildTenSixFifteenFourNine(input,U) {
  const observations=[];
  const observe=(name,ok,detail)=>observations.push({name,pass:!!ok,detail});
  const body=role=>{const p=input.pool[input.roles[role]];if(!p)throw Error("Missing role "+role);return p.body;};
  const s=body("source"),a=body("audit"),f=body("foundation"),p=body("parent_source");
  const map=JSON.parse(body("map")),manual=JSON.parse(body("manual")),inv=JSON.parse(body("inverse")),first=JSON.parse(body("first_complete")),hist=JSON.parse(body("history"));
  const endpoint="child_ten_six_or_fifteen_four_nine_predecessor";
  const ns="P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor";
  const read=(name)=>{
    const re=new RegExp("(?:^|\\n)((?:private )?theorem "+name+"\\b)");
    const m=re.exec(s);if(!m)throw Error("Missing declaration "+name);
    const start=m.index+(m[0][0]==="\n"?1:0);
    const proof=s.indexOf(" := by",start);if(proof<0)throw Error("Missing proof delimiter "+name);
    const rest=s.slice(proof+6),end=rest.search(/\n(?:private theorem |theorem |#print |end )/);
    return {type:s.slice(start+m[1].length,proof),proof:rest.slice(0,end<0?rest.length:end)};
  };
  for(const [sha,row] of Object.entries(input.pool)){
    const actual=U.rawIdentity(U.utf8Encode(row.body));
    observe("whole body "+sha,JSON.stringify(actual)===JSON.stringify(row.record)&&actual.computed_git_blob===sha,{bytes:actual.bytes});
  }
  observe("bounded direct input roles",input.whole_bodies===14&&Object.keys(input.pool).length===14&&Object.keys(input.roles).length===14,{whole_bodies:input.whole_bodies});
  observe("canonical two imports",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth");
  observe("selected namespace",s.includes("\nnamespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  const expectedType="\n    (q : Nat→Nat) (N : Nat)\n    (hq : Admissible N q) (hN : 4≤N)\n    (h0 : nextColumns q N 0=10)\n    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)\n    (h2 : nextColumns q N 2=4)\n    (h3 : nextColumns q N 3=9) :\n    carry q N=0 ∧ q 0=5 ∧ carry q 1=0 ∧ carry q 2=0 ∧\n      backCarry q N 1=0 ∧ backCarry q N 3=0 ∧\n      ((nextColumns q N 1=6 ∧ q 1=3 ∧ q 2=2 ∧ q 3=4 ∧\n        carry q 3=0 ∧ carry q 4=0 ∧\n        backCarry q N 2=0 ∧ backCarry q N 4=1) ∨\n       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=4 ∧\n        carry q 3=1 ∧ carry q 4=0 ∧\n        backCarry q N 2=1 ∧ backCarry q N 4=0) ∨\n       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=9 ∧\n        carry q 3=1 ∧ carry q 4=1 ∧\n        backCarry q N 2=1 ∧ backCarry q N 4=0))";
  const pub=read(endpoint);
  observe("full8 exact statement",pub.type===expectedType&&map.public_type===expectedType&&manual.public_type===expectedType);
  observe("explicit full8 audit type",a.includes("example"+expectedType+" :=\n  "+endpoint+" q N hq hN h0 h1 h2 h3\n"));
  observe("audit imports selected module",a.startsWith("import "+ns+"\n")&&a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
  observe("full axiom queries preserved",s.includes("#print axioms "+endpoint+"\n")&&a.includes("#print axioms "+ns+"."+endpoint+"\n"),"Queries are source text; no axiom audit has executed.");
  observe("one exact parent application",(pub.proof.match(/child_ten_six_or_fifteen_four_nongrowth q N hq hN3 h0 h1 h2/g)||[]).length===1&&pub.proof.includes("have hN3 : 3≤N := Nat.le_trans (by decide : 3≤4) hN"));
  observe("parent exact full7 provider",p.includes("theorem child_ten_six_or_fifteen_four_nongrowth\n    (q : Nat→Nat) (N : Nat)\n    (hq : Admissible N q) (hN : 3≤N)\n    (h0 : nextColumns q N 0=10)\n    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)\n    (h2 : nextColumns q N 2=4) :\n    carry q N=0 := by"));
  observe("public proof solver-free",!/\b(?:omega|simp_all|native_decide|induction|sorry|admit)\b/.test(pub.proof),"Only the numeral3≤4 is discharged by kernel decide.");
  observe("exact initial carries",pub.proof.includes("have hLowZero : carry q 0=0 := rfl")&&pub.proof.includes("simpa only [backCarry,Nat.sub_zero] using hZero"));
  const scalarTypes={
    fringe_outer_phase:" (x c b : Nat)\n    (hb : b≤1) (hc : c=x/10) (hr : 0=(x+b)/10)\n    (he : 10+10*c=2*x+b) :\n    x=5 ∧ c=0 ∧ b=0",
    fringe_second_phase:" (u x c b : Nat)\n    (hu : u=6 ∨ u=15) (hb : b≤1)\n    (hc : c=x/10) (hr : 0=(x+b)/10)\n    (he : u+10*c=2*x+b) :\n    c=0 ∧ ((u=6 ∧ x=3 ∧ b=0) ∨\n      (u=15 ∧ x=7 ∧ b=1))",
    fringe_third_phase:" (x c s b : Nat)\n    (hb : b≤1) (hc : c=x/10) (hr : s=(x+b)/10)\n    (he : 4+10*(c+s)=2*x+b) :\n    b=0 ∧ x=10*s+2 ∧ c=s",
    fringe_fourth_low_zero:" (x c b : Nat)\n    (hb : b≤1) (hc : c=x/10) (hr : 0=(x+b)/10)\n    (he : 9+10*c=2*x+b) :\n    x=4 ∧ c=0 ∧ b=1",
    fringe_fourth_low_one:" (x c b : Nat)\n    (hb : b≤1) (hc : c=(x+1)/10) (hr : 0=(x+b)/10)\n    (he : 9+10*c=2*x+1+b) :\n    b=0 ∧ ((x=4 ∧ c=0) ∨ (x=9 ∧ c=1))"
  };
  for(const [name,type] of Object.entries(scalarTypes))observe("scalar exact input/output "+name,read(name).type===type&&read(name).proof.trim()==="omega");
  observe("width N4 retained",read("fringe_rooms").type===" (N : Nat) (hN : 4≤N) :\n    1<N ∧ 2<N ∧ 3<N"&&!pub.type.includes("4<N")&&!pub.type.includes("hZero"));
  observe("ordinary/reflected adapter",read("fringe_carry_equations").type===" (q : Nat→Nat) (N i : Nat)\n    (hq : Admissible N q) (hi : i<N) :\n    carry q (i+1)=(q i+carry q i)/10 ∧\n      backCarry q N i=(q i+backCarry q N (i+1))/10"&&read("fringe_carry_equations").proof.includes("folded_carry_transition q N i hi hq.2.2.2.1"));
  observe("nongrowth adapter current carry",read("fringe_nongrowing_equation").type===" (q : Nat→Nat) (N i : Nat)\n    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :\n    nextColumns q N i+10*(carry q (i+1)+backCarry q N i) =\n      2*q i+carry q i+backCarry q N (i+1)"&&read("fringe_nongrowing_equation").proof.includes("next_column_no_overflow q N i hi hq.2.2.2.1 hZero"));
  observe("both adapters exact subtraction normalization",[read("fringe_carry_equations"),read("fringe_nongrowing_equation")].every(x=>x.proof.includes("have hIndex : N-1-i=N-(i+1) := by omega")&&x.proof.includes("simpa only [backCarry,hIndex] using")));
  observe("Foundation Admissible projection",f.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"));
  observe("Foundation folded transition interface",f.includes("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by"));
  observe("Foundation nonoverflow interface",f.includes("theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i) := by"));
  observe("Foundation reflected bound interface",f.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)")&&f.includes("theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)\n    (hq : ∀ j, j < L → q j ≤ 18) : backCarry q L i ≤ 1 := by"));
  observe("all four SAME reflected bit bounds",[1,2,3,4].every(k=>pub.proof.includes("backCarry_bounded q N "+k+" hq.2.2.1")));
  observe("third column scalar ports",pub.proof.includes("fringe_third_phase (q 2) (carry q 3) (backCarry q N 2)\n      (backCarry q N 3) (backCarry_bounded q N 3 hq.2.2.1)\n      hCThree hBTwo hEqTwo"));
  observe("distinct fourth scalar ports",pub.proof.includes("fringe_fourth_low_zero (q 3) (carry q 4) (backCarry q N 4)\n        hBackFourBound hCFour hBThree hEqThree")&&pub.proof.includes("fringe_fourth_low_one (q 3) (carry q 4) (backCarry q N 4)\n        hBackFourBound hCFour hBThree hEqThree"));
  observe("explicit correlated assembly",pub.proof.includes("refine ⟨hZero,hQZero,hLowOne,hLowTwo,hBackOne,hBackThree,?_⟩")&&(pub.proof.match(/hLowThree,hLowFour,hBackTwo,hBackFour/g)||[]).length===3&&pub.proof.includes("exact Or.inl")&&pub.proof.includes("exact Or.inr (Or.inl")&&pub.proof.includes("exact Or.inr (Or.inr"));
  observe("eight declared helpers with complete manual coverage",(s.match(/^private theorem /gm)||[]).length===8&&manual.helper_assessments.length===8&&manual.helper_assessments.every(x=>x.nat_values<=4&&typeof x.assessment==="string"&&x.assessment.length>0)&&manual.topics.length===14);
  observe("common fields and exact three-row map",JSON.stringify(map.common_fields)===JSON.stringify(["carry q N=0","q 0=5","carry q 1=0","carry q 2=0","backCarry q N 1=0","backCarry q N 3=0"])&&JSON.stringify(map.rows)===JSON.stringify([[6,3,2,4,0,0,0,1],[15,7,12,4,1,0,1,0],[15,7,12,9,1,1,1,0]]));
  observe("first complete exact selected bytes",first.source.body===s&&first.audit.body===a&&first.source.record.computed_git_blob===input.roles.source&&first.audit.record.computed_git_blob===input.roles.audit);
  observe("exact additive inverse counts",JSON.stringify(inv.counts)===JSON.stringify({pairs:2,stages:2,positions:2,pooled_bodies:3})&&Object.keys(inv.pool).length===3&&inv.unit==="UTF-8 bytes");
  for(const pair of inv.pairs){
    const before=U.utf8Encode(inv.pool[pair.before].body),after=U.utf8Encode(inv.pool[pair.after].body),st=pair.stages[0];
    const removed=U.utf8Encode(inv.pool[st.remove].body),inserted=U.utf8Encode(inv.pool[st.insert].body);
    const forward=new Uint8Array(before.length-removed.length+inserted.length);
    forward.set(before.slice(0,st.offset),0);forward.set(inserted,st.offset);forward.set(before.slice(st.offset+removed.length),st.offset+inserted.length);
    const reverse=new Uint8Array(after.length-inserted.length+removed.length);
    reverse.set(after.slice(0,st.offset),0);reverse.set(removed,st.offset);reverse.set(after.slice(st.offset+inserted.length),st.offset+removed.length);
    observe("inverse both directions "+pair.path,pair.stages.length===1&&st.offset===0&&U.equalBytes(before.slice(st.offset,st.offset+removed.length),removed)&&U.equalBytes(after.slice(st.offset,st.offset+inserted.length),inserted)&&U.equalBytes(forward,after)&&U.equalBytes(reverse,before));
  }
  observe("preparation history preserved without source correction",hist.source_corrections.length===0&&hist.preparation.some(x=>x.status==="PREPARATION_ERROR_BEFORE_COMPARISON")&&hist.comparison_invocations_before_freeze===0);
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.child-ten-six-or-fifteen-four-nine.source-observations.v1",status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_SOURCE_ONLY_UNCOMPILED",total:observations.length,passed:observations.length-failed.length,failed:failed.length,observations,failed_observations:failed,native:0,finite_enumeration:0,ancestor_replay:0};
}
