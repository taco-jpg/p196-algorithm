function reviewG9TwoHComposition(input,U) {
  const observations=[];
  const norm=s=>s.replace(/\s+/g,"");
  const get=role=>input.pool[input.roles[role]].body;
  const sha=role=>input.pool[input.roles[role]].record.computed_git_blob;
  const one=(label,fn)=>{try{const detail=fn();observations.push({label,pass:detail===true,detail:detail===true?"PASS":String(detail)});}catch(e){observations.push({label,pass:false,detail:String(e)});}};
  function part(s,anchor) {
    const a=s.indexOf(anchor);if(a<0)throw Error("Declaration missing: "+anchor);
    const h=a+anchor.length, sep=s.indexOf(" :\n",h), b=s.indexOf(" := by\n",h);
    if(sep<0||b<0||sep>b)throw Error("Declaration separator missing: "+anchor);
    const p=b+" := by\n".length, e=s.indexOf("\n#print axioms",p);
    return {header:s.slice(h,sep).trim(),result:s.slice(sep+3,b).trim(),proof:s.slice(p,e<0?s.length:e).trim()};
  }
  function firstConj(r) {
    if(r[0]!=="(")throw Error("First conjunct does not start with an outer parenthesis");
    let d=0;for(let i=0;i<r.length;i++){if(r[i]==="(")d++;if(r[i]===")")d--;if(d===0){const tail=r.slice(i+1).trim();if(!tail.startsWith("∧"))throw Error("Missing appended conjunction");return {first:r.slice(1,i),tail:tail.slice(1).trim()};}}
    throw Error("Unclosed parenthesis");
  }
  const s=get("selected_source"),a=get("selected_audit");
  const d=part(s,"theorem g_six_eight_two_four_nine_two_h_parents\n");
  const da=part(a,"example\n");
  const dp=part(get("core_source"),"theorem g_six_eight_two_four_nine_parents\n");
  const df=part(get("finite_source"),"theorem numeric_after_eight_no_five_h_roots\n");
  const dt=part(get("triple_source"),"theorem numeric_after_one_no_fifteen_two_zero\n");
  const c=firstConj(d.result),f=JSON.parse(get("first_complete"));
  one("Whole selected and direct-input custody",()=>{
    for(const [key,v] of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(r,v.record,key);if(r.computed_git_blob!==key)throw Error("Pool key mismatch "+key);}
    const ai=JSON.parse(get("author_input"));
    for(const v of ai.bodies){const q=input.pool[v.record.computed_git_blob];if(!q||q.body!==v.body)throw Error("Author whole body not retained "+v.key);}
    return sha("selected_source")==="6ee4d51cfc7e15816aa7ace09a6a9d1d1377ac9a"&&sha("selected_audit")==="da65245e8ba75ae9bd9f194a2643dc7d9d661bc0"&&f.source_body===s&&f.selected.source.computed_git_blob===sha("selected_source")&&f.selected.audit.computed_git_blob===sha("selected_audit");
  });
  one("Full12 caller and imported audit",()=>{
    const header="(n t : Nat) (hn : 0<n) (ht : 9≤t) (h g : Nat→Nat) (J K : Nat) (hh : Canonical (orbit n (t-1)) h J) (hg : Canonical (orbit n t) g K) (hK : 5≤K) (hWord : columnSum g K 0=6 ∧ columnSum g K 1=8 ∧ columnSum g K 2=2 ∧ columnSum g K 3=4 ∧ columnSum g K 4=9)";
    return norm(d.header)===norm(header)&&norm(da.header)===norm(d.header)&&norm(da.result)===norm(d.result)&&norm(da.proof)==="exactg_six_eight_two_four_nine_two_h_parentsnthnhthgJKhhhghKhWord"&&a.includes("#print axioms g_six_eight_two_four_nine_two_h_parents")&&s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&a.includes("open SevenColumnProjection");
  });
  one("Entire core result retained with only caller age strengthened",()=>{
    return norm(c.first)===norm(dp.result)&&norm(dp.header.replace("(ht : 1≤t)","(ht : 9≤t)"))===norm(d.header)&&norm(d.proof).includes("refine⟨hWhole,?_⟩rcaseshWholewith⟨_,_,_,_,hFree,hCases⟩")&&norm(f.retained_whole_parent_result)===norm(dp.result);
  });
  one("Exact12/8/8 applications and inherited age/width domains",()=>{
    const p=norm(d.proof);
    const fc="P196.Direct196Nongrowth.HFiveFiniteRankCertificate.numeric_after_eight_no_five_h_rootsn(t-1)hnhTime.2hJhhhJ5";
    const tc="P196.Direct196Nongrowth.FifteenTwoZeroObstruction.numeric_after_one_no_fifteen_two_zeron(t-1)hn(Nat.le_trans(bydecide:1≤8)hTime.2)hJhh(Nat.le_trans(bydecide:3≤5)hJ5)";
    const pc="P196.Direct196Nongrowth.GSixEightTwoFourNineParents.g_six_eight_two_four_nine_parentsnthnhTime.1hgJKhhhghKhWord";
    const fh="(n t : Nat) (hn : 0 < n) (ht : 8 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)";
    const th="(n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)";
    return [pc,fc,tc].every(x=>p.includes(x)&&p.split(x).length===2)&&norm(df.header)===norm(fh)&&norm(dt.header)===norm(th)&&norm(df.result)===norm("¬ (wordPrefix (columnSum d L) 5 ∈ finiteHRoots)")&&norm(dt.result)===norm("¬ (columnSum d L 0 = 15 ∧ columnSum d L 1 = 2 ∧ columnSum d L 2 = 0)")&&norm(s).includes("privatetheorempreceding_age(t:Nat)(ht:9≤t):1≤t∧8≤t-1:=byomega")&&p.includes("havehJ5:5≤J:=Nat.le_trans(bydecide:5≤9)hWhole.2.1");
  });
  one("Five finite-root memberships and exact nongrowing elimination",()=>{
    const roots="def finiteHRoots : List Word := [[3,4,1,2,4],[15,11,0,4,5],[15,11,0,4,14],[15,11,0,13,5],[15,11,0,13,14]]";
    const wp=norm(get("word_provider"));
    const p=norm(d.proof);
    return norm(get("finite_source")).includes(norm(roots))&&wp.includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"))&&wp.includes(norm("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n"))&&norm(s).includes("rcasesh3withh3|h3<;>rcasesh4withh4|h4")&&norm(s).includes("rw[h0,h1,h2,h3,h4]decide")&&p.includes("rcaseshNGwith⟨_,_,hH0,hH1,hH2,hH3,hH4,_⟩")&&p.includes("rw[hH0,hH1,hH2,hH3,hH4]decide))")&&p.includes("exactFalse.elim(hNoFinite(zero_h_family_member(columnSumhJ)hH0hH1hH2hH3hH4))");
  });
  one("Growing branch joins use the same coefficient equalities",()=>{
    const p=norm(d.proof);
    return p.includes("rcaseshGrowingwith⟨hGrow,hKJ,hH0,hLow1,hArms,hLast⟩")&&p.includes("rcaseshArmswithhTwo|hElevenZero|hElevenNine")&&p.includes("rcaseshTwowith⟨hH1,_,_,hH2,_,_,_⟩exactFalse.elim(hNoTriple⟨hH0,hH1,hH2⟩)")&&p.includes("rcaseshElevenZerowith⟨hH1,_,_,hH2,_,_,hThird⟩")&&p.includes("hThird.elim(funz=>Or.inlz.1)(funz=>Or.inrz.1)")&&p.includes("hLast.elim(funz=>Or.inlz.1)(funz=>Or.inrz.1)");
  });
  one("Complete two-tail conclusion and unforced fifth reflected bit",()=>{
    const tail="carry (columnSum h J) J = 1 ∧ K = J + 1 ∧ columnSum h J 0 = 15 ∧ columnSum h J 1 = 11 ∧ columnSum h J 2 = 9 ∧ columnSum h J 3 = 13 ∧ carry (columnSum h J) 1 = 1 ∧ carry (columnSum h J) 2 = 1 ∧ carry (columnSum h J) 3 = 1 ∧ carry (columnSum h J) 4 = 1 ∧ backCarry (columnSum h J) J 1 = 1 ∧ backCarry (columnSum h J) J 2 = 1 ∧ backCarry (columnSum h J) J 3 = 1 ∧ ((columnSum h J 4 = 5 ∧ carry (columnSum h J) 5 = 0 ∧ backCarry (columnSum h J) J 4 = 0) ∨ (columnSum h J 4 = 14 ∧ carry (columnSum h J) 5 = 1 ∧ backCarry (columnSum h J) J 4 = 1)) ∧ backCarry (columnSum h J) J 5 ≤ 1";
    return norm(c.tail)===norm(tail)&&norm(d.proof).includes("rcaseshElevenNinewith⟨hH1,hLow2,hBack1,hH2,hLow3,hBack2,hH3,hLow4,hBack3⟩exact⟨hGrow,hKJ,hH0,hH1,hH2,hH3,hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,hLast,hFree⟩");
  });
  one("Frozen source-only history and external closed-dependency bindings",()=>{
    const ar=JSON.parse(get("author_review")),ci=JSON.parse(get("core_peer_index")),cr=JSON.parse(get("core_peer_review")),ti=JSON.parse(get("triple_peer_index"));
    return ar.author_comparison_runs===0&&ar.source_changes===0&&ar.native_execution===0&&ci.selected_source.computed_git_blob===sha("core_source")&&cr.result.selected_source_corrections===0&&ci.review.computed_git_blob===sha("core_peer_review")&&get("triple_peer_review").includes(sha("triple_source"))&&get("triple_peer_review").includes("SOURCE")&&get("finite_author_review").includes(sha("finite_source"))&&input.history.peer_comparison_runs_before_intent===0&&input.operations.native===0&&input.operations.rank===0&&input.operations.inverse===0;
  });
  return {schema:"p196-G9-two-H-independent433-checks-v1",scope:input.scope,selected_source:input.pool[input.roles.selected_source].record,selected_audit:input.pool[input.roles.selected_audit].record,observations,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),total:observations.length,qualification:"Static source/API and immutable-body comparison only. No Lean, native, inverse, rank, numeric-model, author or ancestor invocation."};
}