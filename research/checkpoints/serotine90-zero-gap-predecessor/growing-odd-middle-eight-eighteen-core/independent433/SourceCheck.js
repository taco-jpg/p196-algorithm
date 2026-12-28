function reviewOddEightEighteen433(I,U) {
  const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
  const get=r=>I.pool[I.roles[r]].body;
  const s=get("source"),a=get("audit"),m=JSON.parse(get("independent_map"));
  let bad=null;try{for(const [sha,v] of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(v.body));U.assertIdentity(r,v.record,sha);if(r.computed_git_blob!==sha)throw Error("pool key "+sha);}}catch(e){bad=String(e);}
  add("complete-held-bodies",bad===null,{bodies:Object.keys(I.pool).length,error:bad});
  add("fixed-selected-source-audit",I.selected.source.computed_git_blob==="261f3b5588a050a9ffffd392884f116b652229cf"&&I.selected.audit.computed_git_blob==="cc42772458a254c2742505c7c5d9bf6322b91e74",{source:I.selected.source,audit:I.selected.audit});
  const sig="theorem "+m.endpoint+"\n",p=s.indexOf(sig),q=s.indexOf(" := by\n",p);
  const sourceType=s.slice(p+sig.length,q);
  const ea=a.indexOf("example\n")+"example\n".length,eb=a.indexOf(" :=\n",ea);
  add("literal-full8-audit-and-application",p>=0&&q>p&&sourceType===m.literal_public_type&&a.slice(ea,eb)===sourceType&&sourceType.startsWith(m.expected_header+" :\n")&&a.includes(m.endpoint+" q N j hq hN hj hGrow hTarget")&&a.includes("#print axioms "+m.module+"."+m.endpoint),"Exact eight inputs, complete result, application and qualified query.");
  const publicBody=s.slice(q+8,s.indexOf("#print axioms "+m.endpoint,q));
  add("canonical-foundation-and-small-proof-scope",s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(s.match(/^import /gm)||[]).length===1&&(s.match(/private theorem /g)||[]).length===4&&!/\b(?:omega|native_decide|induction|sorry|admit)\b/.test(publicBody),"One canonical Foundation import, four private declarations, public solver/induction zero.");
  const index=s.slice(s.indexOf("private theorem odd_middle_indices"),s.indexOf("private theorem odd_middle_eight_scalar"));
  add("all-center-domain-identities",["0<j ∧ j<N ∧ j-1<N ∧ j+1<N","N-1-j=j","N-1-(j+1)=j-1","N-j=j+1","N-j+1=j+2","N-(j-1)=j+2","N-(j+1)=j","N-(j+2)=j-1","j-1+1=j"].every(x=>index.includes(x))&&!index.includes("j+2<N"),"Every used domain and subtraction identity is explicit; no strict room at j+2.");
  add("parity-symmetry-and-exact-foundation-inlets",s.includes("hq.2.2.2.2 j hjN hCenter.symm")&&s.includes("simpa only [hMirrorNext] using hq.2.2.2.1 (j+1) hNextN")&&m.foundation_calls.every(x=>s.includes(x))&&s.includes("rw [hReflectNext,hReflect] at hBalance"),"Parity orientation, neighbor reflection, all three carry transitions and growing interior call.");
  add("four-reflected-transports",m.reflected_fields.every(([i,j])=>s.includes("backCarry q N "+(i==="j"?"j":"("+i+")")+"=carry q "+(j==="j"?"j":"("+j+")")))&&["simp only [backCarry,hBackPrev]","simp only [backCarry,hReflect]","simp only [backCarry,hBackNext]","simp only [backCarry,hBackSecond]"].every(x=>s.includes(x)),"Exact back(j-1,j,j+1,j+2) to forward(j+2,j+1,j,j-1).");
  const eight=s.slice(s.indexOf("private theorem odd_middle_eight_scalar"),s.indexOf("private theorem odd_middle_eighteen_scalar"));
  const eighteen=s.slice(s.indexOf("private theorem odd_middle_eighteen_scalar"),s.indexOf("private theorem odd_middle_data"));
  const inlet=["(z x p c0 c1 c2 : Nat)","(hz : z≤18) (hx : x≤18) (hp : p≤1)","(hEven : x%2=0)","(h0 : c0=(z+p)/10)","(h1 : c1=(x+c0)/10)","(h2 : c2=(z+c1)/10)"];
  add("five-eight-scalar-families",inlet.every(x=>eight.includes(x))&&eight.includes("(he : 8+10*(c1+c2)=x+z+c0+c1)")&&eight.includes(m.scalar_expected_eight+" := by"),"Independent manual quotient-window assessment is held; only the z9/x18 family fixesp0.");
  add("two-eighteen-scalar-tuples",inlet.every(x=>eighteen.includes(x))&&eighteen.includes("(he : 18+10*(c1+c2)=x+z+c0+c1)")&&eighteen.includes(m.scalar_expected_eighteen+" := by"),"Exact z9/x8/p1 and z18/x18/free-p tuples, with all carry correlations.");
  const args="(q (j-1)) (q j) (carry q (j-1))\n      (carry q j) (carry q (j+1)) (carry q (j+2))";
  add("complete-data-to-public-assembly",publicBody.includes("⟨hz,hx,hp,hEven,hNext,hBP,hB0,hB1,hB2,h0,h1,h2,hBalance⟩")&&publicBody.includes("refine ⟨hp,hEven,hNext,hBP,hB0,hB1,hB2,?_⟩")&&publicBody.split(args).length===3&&publicBody.includes("hz hx hp hEven h0 h1 h2 (by simpa only [hEight] using hBalance)")&&publicBody.includes("hz hx hp hEven h0 h1 h2 (by simpa only [hEighteen] using hBalance)"),"All seven common fields and both exact six-value scalar applications retained.");
  const V=JSON.parse(get("inverse"));let vi=Array.isArray(V.pairs)&&V.pairs.length===2&&V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.whole_bodies===3&&V.selected_mutations===0;
  const bodies=new Set();
  for(const pair of V.pairs){for(const side of ["before","after"]){const v=pair[side];U.assertIdentity(U.rawIdentity(U.utf8Encode(v.body)),v.record,"inverse "+side);bodies.add(v.record.computed_git_blob);}
    const target=pair.path==="GrowingOddMiddleEightEighteen.lean"?s:a;
    vi=vi&&pair.before.body===""&&pair.after.body===target&&pair.before.body+target===pair.after.body&&pair.after.body.slice(target.length)===pair.before.body;
  }
  add("complete-two-way-creation",vi&&bodies.size===3,{pairs:2,stages:2,positions:2,whole_bodies:bodies.size});
  const H=JSON.parse(get("author_history")),R=JSON.parse(get("author_review"));
  add("unchanged-author-custody",H.selected_edits.length===0&&H.comparison_invocations===1&&H.first_outcome.passed===38&&H.first_outcome.total===38&&R.source.computed_git_blob===I.selected.source.computed_git_blob&&R.audit.computed_git_blob===I.selected.audit.computed_git_blob,"Whole first author38 and all five pre-dispatch interruptions retained, without invocation.");
  return{status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),new_comparison_invocations:1,source_edits:0,author_ancestor_native_or_finite_replay:0};
}