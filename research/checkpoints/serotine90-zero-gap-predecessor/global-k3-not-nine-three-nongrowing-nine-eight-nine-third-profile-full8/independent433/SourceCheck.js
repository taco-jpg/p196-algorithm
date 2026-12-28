function checkNineEightNinePeer433(I,U){
  const obs=[];
  const add=(name,ok,detail=null)=>obs.push({name,pass:!!ok,...(detail===null?{}:{detail})});
  const norm=s=>s.replace(/\s+/g,"");
  function same(body,r){const a=U.rawIdentity(U.utf8Encode(body,33554432));return a.bytes===r.bytes&&a.computed_git_blob===r.computed_git_blob&&a.sha256===r.sha256;}
  const A=JSON.parse(I.author_input.body),AR=JSON.parse(I.author_review.body);
  const get=role=>A.pool[A.roles[role]].body;
  const S=get("source"),AU=get("audit"),P=get("parent_source");
  function block(s,name){
    const hit=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);
    if(!hit)throw Error("missing declaration "+name);
    const tail=s.slice(hit.index),next=/\n(?=(?:private )?theorem |#print |end )/.exec(tail);
    return (next?tail.slice(0,next.index):tail).trim();
  }
  function split(s){
    const k=s.indexOf(" := by\n");if(k<0)throw Error("missing proof delimiter");
    return {head:s.slice(0,k),proof:s.slice(k+8)};
  }
  function decl(s,name){
    const v=split(block(s,name)),q=v.head.indexOf(") :\n");
    if(q<0)throw Error("missing type delimiter "+name);
    return {binders:v.head.slice(v.head.indexOf("\n")+1,q+1).trim(),type:v.head.slice(q+4).trim(),proof:v.proof};
  }
  const name="global_not_nine_three_nongrowing_nine_eight_nine_third_profile";
  const parentName="global_not_nine_three_nongrowing_nine_eight_correlated_profile";
  const pub=decl(S,name),par=decl(P,parentName),actual=split(block(S,"actual_third_profile")).proof;
  const incoming=block(S,"incoming_third_phases"),ray=block(S,"incoming_five_reflected_one"),filter=block(S,"third_nine_guard_filter");
  const starts=[...AU.matchAll(/^example\b/gm)].map(x=>x.index);
  const examples=starts.map((start,i)=>{
    const end=i+1<starts.length?starts[i+1]:AU.indexOf("\n#print ",start);
    const v=split(AU.slice(start,end<0?AU.length:end).trim()),q=v.head.indexOf(") :\n");
    if(q<0)throw Error("audit delimiter");
    return {binders:v.head.slice(7,q+1).trim(),type:v.head.slice(q+4).trim(),proof:v.proof.trim()};
  });
  const payload=pub.type.slice(pub.type.lastIndexOf("let U := columnSum p L"));
  add("exact selected pair",A.roles.source==="5b4ec63afccedba9cb3185adc95668b800f04772"&&A.roles.audit==="01f0683bb11bf7a7e806b6355ecade28025b079f");
  add("whole author input/index/review identities",[I.author_input,I.author_index,I.author_review].every(x=>same(x.body,x.record)));
  const bad=Object.entries(A.pool).filter(([sha,x])=>sha!==x.record.computed_git_blob||!same(x.body,x.record)).map(([sha])=>sha);
  add("34 whole direct author members",Object.keys(A.pool).length===34&&bad.length===0,bad);
  add("three exact wrapper supplements",Object.keys(I.supplements).length===3&&Object.values(I.supplements).every(x=>same(x.body,x.record)));
  add("original8 literal",norm(pub.binders)===norm(par.binders));
  add("whole parent retained",norm(pub.type).startsWith(norm("("+par.type+") ∧")));
  add("one same parent application",(pub.proof.match(new RegExp(parentName,"g"))||[]).length===1&&pub.proof.includes("refine ⟨hParent,?_⟩"));
  add("returned10 order",pub.proof.includes("intro p L hHistory hEleven hcU hcT hcR hGNine hUEight hGTwo"));
  add("same history feeds parent payload",pub.proof.includes("(hParent.2 p L hHistory hEleven hcU hcT hcR hGNine hUEight)"));
  add("public solver zero",!/\bomega\b|\bnative_decide\b/.test(pub.proof));
  add("full8/18 examples present",examples.length===2);
  add("full8 type and binders literal",norm(examples[0].type)===norm(pub.type)&&norm(examples[0].binders)===norm(pub.binders));
  add("full18 complete payload",norm(examples[1].type)===norm(payload));
  const extra=`(p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hGNine : columnSum g W 1=9) (hUEight : columnSum p L 1=8)
    (hGTwo : columnSum g W 2=9)`;
  add("full18 ordered binders",norm(examples[1].binders)===norm(pub.binders+extra));
  add("full8 application",norm(examples[0].proof)===norm("exact "+name+" t ell W d e g hCommon hK3"));
  add("full18 application",norm(examples[1].proof)===norm("exact ("+name+" t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hGNine hUEight hGTwo"));
  add("both axiom queries",S.includes("#print axioms "+name)&&AU.includes("#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingNineEightNineThirdProfile."+name));
  add("same actual predecessor reused",actual.includes("a,N,ha,hWidthGrow,hGrow,hActualMap,hA1,hALow2,hA2,hALow3")&&actual.includes("(orbit 196 (t-7)) a N ha"));
  add("room from existing history",get("original_parent").includes("Canonical (orbit 196 (t - 6)) p L ∧ 29 ≤ L ∧")&&actual.includes("have hN : 5≤N := by omega"));
  add("W=L and same Q/G map",actual.includes("have hWL : W=L := by omega")&&actual.includes("have hQMap : ∀ m, m<L → Q U L m=G m"));
  add("exact reflected3 inlet",["have hUBack3 : backCarry U L 3=0 := hB0","have hTBack3 : backCarry (T U L) L 3=1 := hB1","have hRBack3 : backCarry (R U L) L 3=0 := hB2"].every(x=>actual.includes(x)));
  add("current incoming low in balance",incoming.includes("A 3+A 2+carry A 3+backCarry A N 3 at hRaw")&&incoming.includes("rw [hOutput,hPrevious,hLow] at hRaw"));
  add("zero-offset cases are direct",incoming.includes("scalar_incoming_five")&&incoming.includes("scalar_incoming_six"));
  add("zero phase freedom retained",payload.includes("(A 3=0 ∧ carry A 4=0 ∧ backCarry A N 3=0) ∨"));
  add("high phase all correlated ones",payload.includes("A 2=15 ∧ A 3=9 ∧ carry A 3=1 ∧ carry A 4=1 ∧\n          backCarry A N 3=1 ∧ backCarry A N 4=1"));
  add("only positive offset3 applied",(S.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===1&&incoming.includes("A N 3 6 3 (backCarry A N 2)"));
  const rayHeader=`(m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hi : i<N) (hGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hKNine : k i=9) (hLow : carry m i=1)
    (hMBack : backCarry m N i=0) (hKBack : backCarry k (N+1) i=0) : False`;
  add("exact full14 admitted ray header",norm(get("zero_ray")).includes(norm(rayHeader)));
  const admission=JSON.parse(get("zero_ray_admission"));
  add("existing ray admission source",admission.accepted_modules["P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"].source.computed_git_blob===A.roles.zero_ray);
  add("single ray call exact14 operands",(S.match(/GrowingMatchedNineZeroRay\.growing_matched_nine_zero_ray_impossible/g)||[]).length===1&&norm(ray).includes(norm("A U N 4 hA hU (by omega) hGrow hMap hANine hUNine hLow4 hBack4 hZero")));
  add("ray includes whole outer-column map",ray.includes("(hMap : ∀ m, m<N+1 → nextColumns A N m=U m)")&&actual.includes("have hWholeMap : ∀ m, m<N+1 → nextColumns A N m=U m"));
  add("local ray nines derived",ray.includes("obtain ⟨hUNine,hANine⟩ := scalar_ray_pair")&&ray.includes("hGrow hMap hANine hUNine"));
  add("complete exact profile projection chain",I.supplements.one_nine_clock.body.includes("previous : OneNineEntryProfiledRun t L k W d e g")&&I.supplements.one_nine_entry.body.includes("original : StrongEntryProfiledRun t L k W d e g")&&I.supplements.strong_entry.body.includes("entry : EntryFrontier.EntryProfiledRun t L k W d e g")&&actual.includes("hFull.previous.original.entry.full.profiled"));
  add("entry width orientation and E map",get("entry_frontier").includes("incoming_width : W + 1 = L")&&actual.includes("hFull.previous.original.entry.incoming_columns m (by omega)"));
  add("existing E3 exclusions projected",get("profiled_frontier").includes("columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8")&&actual.includes("hProfile.three (by rfl) 3 (by omega)")&&actual.includes("exact ⟨hx.2.2.1,hx.2.2.2.1⟩"));
  add("G balance current low and reflected join",filter.includes("rw [hGE 3 (by omega),hG2,hLow3,hBackJoin] at hRaw")&&filter.includes("exact hRaw"));
  add("G3 exclusions stop at12/17",payload.includes("(G 3≠12 ∧ G 3≠17)")&&!payload.includes("G 3≠18"));
  add("G3 eighteen retained",payload.includes("(U 3=6 ∧ T U L 3=14 ∧ R U L 3=8 ∧ G 3=18 ∧ h=1 ∧ k=0 ∧ j=1)"));
  const nine=payload.slice(payload.indexOf("(G 3=9 →"),payload.indexOf("∃ (a : Nat"));
  add("three G3nine rows",["U 3=5 ∧ T U L 3=12 ∧ R U L 3=4","U 3=6 ∧ T U L 3=14 ∧ R U L 3=9","U 3=9 ∧ T U L 3=9 ∧ R U L 3=9"].every(x=>nine.includes(x))&&(nine.match(/ ∨/g)||[]).length===2);
  add("three distinct low4 tuples",["carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=0","carry U 4=0 ∧ carry (T U L) 4=1 ∧ carry (R U L) 4=1","carry U 4=1 ∧ carry (T U L) 4=0 ∧ carry (R U L) 4=1"].every(x=>nine.includes(x)));
  const copies=JSON.parse(get("donor_copies")).copies;
  add("eight literal copies",copies.length===8&&copies.every(x=>S.includes(x.declaration)&&A.pool[x.donor.computed_git_blob].body.includes(x.declaration)));
  add("21 manual scalar implications",I.manual_review.scalar_assessments.length===21&&I.manual_review.scalar_assessments.every(x=>S.includes("private theorem "+x.name+" ")||S.includes("private theorem "+x.name+"\n")));
  add("16 manual interface topics",I.manual_review.topics.length===16&&I.manual_review.selected_source_corrections.length===0);
  add("logical row assemblies solver-free",["third_scalar_rows","third_nine_rows","third_filtered_rows"].every(n=>!/\bomega\b/.test(split(block(S,n)).proof)));
  const inv=JSON.parse(get("creation_inverse"));
  function ib(r){const x=inv.complete_bodies[r.computed_git_blob];if(typeof x==="string")return x;if(x&&typeof x.body==="string")return x.body;throw Error("missing inverse body");}
  let ok=true,stages=0,positions=0;const details=[];
  for(const pair of inv.pairs){
    let cur=ib(pair.before);
    for(const st of pair.stages){
      stages++;positions+=st.positions.length;
      const before=ib(st.before),after=ib(st.after);
      let fw=before,rv=after,sp=true;
      for(const p of st.positions)sp=sp&&before.slice(p.before_char_start,p.before_char_end)===p.old_text&&after.slice(p.after_char_start,p.after_char_end)===p.new_text&&U.utf8Encode(before.slice(0,p.before_char_start),33554432).length===p.before_utf8_start&&U.utf8Encode(after.slice(0,p.after_char_start),33554432).length===p.after_utf8_start;
      for(const p of [...st.positions].sort((a,b)=>b.before_char_start-a.before_char_start))fw=fw.slice(0,p.before_char_start)+p.new_text+fw.slice(p.before_char_end);
      for(const p of [...st.positions].sort((a,b)=>b.after_char_start-a.after_char_start))rv=rv.slice(0,p.after_char_start)+p.old_text+rv.slice(p.after_char_end);
      const pass=cur===before&&same(before,st.before)&&same(after,st.after)&&sp&&fw===after&&rv===before;
      details.push({role:pair.role,stage:st.ordinal,pass});ok=ok&&pass;cur=after;
    }
    ok=ok&&cur===ib(pair.after)&&same(cur,pair.after);
  }
  add("complete inverse both directions",ok,details);
  add("inverse2/5/5/6",inv.pairs.length===2&&stages===5&&positions===5&&Object.keys(inv.complete_bodies).length===6);
  add("inverse selected endpoints",inv.pairs.find(x=>x.role==="source").after.computed_git_blob===A.roles.source&&inv.pairs.find(x=>x.role==="audit").after.computed_git_blob===A.roles.audit);
  add("first pair and staged source preserved",ib(inv.pairs[0].stages[0].after)===get("first_source")&&ib(inv.pairs[0].stages[1].after)===get("unpublished_guard_balance_source")&&ib(inv.pairs[1].stages[0].after)===get("first_audit"));
  add("closed parent peer joined",JSON.parse(get("parent_peer_review")).selected.source.computed_git_blob===A.roles.parent_source);
  add("author231 result retained",AR.source_comparison.result.check_count===231&&AR.source_comparison.result.passed===231&&AR.source_comparison.result.failed.length===0&&AR.source_comparison.one_invocation===true);
  const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  add("no placeholder or Nat.find seam",!/\b(?:sorry|admit|unsafe)\b|^axiom\b|\bNat\.find\b/m.test(lean));
  const failures=obs.filter(x=>!x.pass);
  return {schema:"p196.nine-eight-nine.independent433.comparison.v1",status:failures.length?"FAILED_SOURCE_OBSERVATIONS":"PASS_BOUNDED_SOURCE_REVIEW_NATIVE_UNRUN",counts:{total:obs.length,passed:obs.length-failures.length,failed:failures.length},observations:obs,failures,manual_scalar_assessments:21,manual_topics:16,operations:{new_bounded_comparison:1,old_author_or_ancestor_gate:0,native:0,finite_enumeration:0}};
}