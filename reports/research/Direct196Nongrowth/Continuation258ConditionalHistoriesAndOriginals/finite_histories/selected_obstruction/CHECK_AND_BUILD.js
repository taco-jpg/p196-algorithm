"use strict";

/* Portable DATA-only builder/checker. No Lean, network, subprocess, or model search. */
function run(inputs) {
  const H = new Function(inputs.hash_helper.content + ";return{utf8,sha256,gitBlob}")();
  const pin = s => ({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const J = x => JSON.stringify(x);
  const norm = s => s.replace(/\s+/g,"");
  const checks = [];
  const check = (id,ok,detail) => {checks.push({id,pass:!!ok,detail});if(!ok)throw new Error(id+": "+J(detail));};
  const eq = (id,x,y) => check(id,J(x)===J(y),{actual:x,expected:y});
  const known = {
    conditional18:"b1f5d17f0afd938c487603aaf0e247a989be6f25",
    prior_numeric_review:"8134510eeb378e21e4405f5b8ab04a9def440a4c",
    actual_u13_admission:"625d03e776eac85fdb12f93919039e75166d9711",
    actual_u13_source:"bd1103a2cf680251a80a9d25d3cb4321a17113ab",
    mirror_selected_source:"bfc8ca2945d0d0c3140fd27826a94d3e8d70777a",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    preliminary_note:"25e5885f80b55382146a1f3d68c07f9eda7a8512"
  };
  const hp=pin(inputs.hash_helper.content);
  eq("hash-helper-genuine-Git",hp.git_blob,"5e84fe58ecc2e476d239fe26eac9ef875b18a884");
  eq("hash-helper-descriptor",hp,{bytes:inputs.hash_helper.bytes,sha256:inputs.hash_helper.sha256,git_blob:inputs.hash_helper.git_blob});
  for (const [name,sha] of Object.entries(known)) {
    const b=inputs.bodies[name],p=pin(b.content);
    eq(name+"-Git",p.git_blob,sha);
    eq(name+"-complete-pin",p,{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob});
  }
  const D=JSON.parse(inputs.bodies.conditional18.content);
  const P=JSON.parse(inputs.bodies.prior_numeric_review.content);
  const A=JSON.parse(inputs.bodies.actual_u13_admission.content);
  const actual=inputs.bodies.actual_u13_source.content;
  const mirror=inputs.bodies.mirror_selected_source.content;
  const foundation=inputs.bodies.foundation.content;
  const prelim=JSON.parse(inputs.bodies.preliminary_note.content);
  eq("dataset-three-prefix-groups",D.results.length,3);
  eq("prior-review-eighteen-histories",P.histories.length,18);
  eq("prior-review-fixed-dataset-binding",P.inputs.exploration.git_blob,known.conditional18);
  eq("prior-review-Foundation-binding",P.inputs.foundation.git_blob,known.foundation);
  eq("prior-review-verdict",P.checks_failed,0);
  eq("actual-U13-genuine-admission-status",A.status,"ADMITTED");
  check("actual-U13-admission-complete-source-binding",inputs.bodies.actual_u13_admission.content.includes(known.actual_u13_source),known.actual_u13_source);
  check("actual-U13-admission-same-selected-scope",A.scope.includes("Same selected exit")&&A.scope.includes("thirteen-argument"),A.scope);
  const actualName="actual196_q_sixteen_five_nine_swapped_r_five_four_paired_thirteen_return";
  const ai=actual.indexOf("theorem "+actualName);
  const ae=actual.indexOf("    (hpal : Palindrome (orbit 196 (t+7))) :",ai);
  check("actual-U13-public-domain-located",ai>=0&&ae>ai,{ai,ae});
  const actualDomain=actual.slice(ai,ae+"    (hpal : Palindrome (orbit 196 (t+7))) :".length);
  const domainSnippets=[
    "(t : Nat) (d : Nat → Nat) (L : Nat)",
    "(hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)",
    "(hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])",
    "(hcU : carry (columnSum d L) L = 0)",
    "(hcT : carry (nextColumns (columnSum d L) L) L = 0)",
    "(hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)",
    "(hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) = 1)",
    "(hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)",
    "(hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)",
    "(hpal : Palindrome (orbit 196 (t+7)))"
  ];
  // hcQ is checked separately with its exact accepted spelling below.
  domainSnippets.splice(6,1,"(hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)");
  domainSnippets.forEach((s,i)=>check("actual-U13-domain-"+i,norm(actualDomain).includes(norm(s)),s));
  const actualCertificate =
    "k≤selected ∧ selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧ "+
    "Q (selected-1)=9 ∧ carry Q selected=0 ∧ carry Q (L-(selected-1))=1 ∧ "+
    "carry S selected=1 ∧ carry S (L+1-selected)=0 ∧ "+
    "carry Z selected=1 ∧ carry Z (L+1-selected)=0 ∧ "+
    "(∀ p, k≤p → p<selected → Q p=9)";
  check("actual-U13-full-selected-certificate",norm(actual).includes(norm(actualCertificate)),actualCertificate);
  check("actual-U13-three-branch-guards",norm(actual).includes(norm("Q 5 = 16 → u 10 = 5 → Q 11 = 9 →")),"Conclusion-side guards retained.");
  check("actual-U13-whole-pair-stop-retained",actual.includes("∃ pairCount, MirroredPairedStop")&&actual.includes("PairedThirteenActualProfile"),"No replacement pair or selected witness.");
  check("actual-U13-width-thirty",norm(actual).includes("30≤L"),"A later selected-branch consequence, not an extra input premise.");
  const mirrorName="mirrored_nine_run_has_first_exit";
  const mi=mirror.indexOf("theorem "+mirrorName),me=mirror.indexOf(" := by",mi);
  check("accepted-mirrored-exit-interface-located",mi>=0&&me>mi,{mi,me});
  const mirrorHeader=mirror.slice(mi,me);
  const mirrorExpected=
    "let s := nextColumns q L let t := nextColumns s (L+1) "+
    "∃ j, i≤j ∧ j<L ∧ (q j=10 ∨ q j=11 ∨ q j=14) ∧ "+
    "q (j-1)=9 ∧ carry q j=0 ∧ carry q (L-(j-1))=1 ∧ "+
    "carry s j=1 ∧ carry s (L+1-j)=0 ∧ "+
    "carry t j=1 ∧ carry t (L+1-j)=0 ∧ "+
    "(∀ k, i≤k → k<j → q k=9)";
  check("accepted-mirrored-exit-complete-result",norm(mirrorHeader).includes(norm(mirrorExpected)),mirrorExpected);
  check("accepted-mirrored-exit-uniform-smallness-premise",
    norm(mirrorHeader).includes(norm("(hsmall : ∀ j, j < L → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j ≤ 9)")),
    "The fixed models fail this premise.");
  const foundationSnippets=[
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
    "def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
    "def reverse10 (n : Nat) : Nat := reverseFuel n n 0",
    "def Palindrome (n : Nat) : Prop := reverse10 n = n",
    "def step (n : Nat) : Nat := n + reverse10 n",
    "def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)",
    "theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b"
  ];
  foundationSnippets.forEach((s,i)=>check("Foundation-exact-API-"+i,foundation.includes(s),s));
  const oi=foundation.indexOf("theorem orbit_add");
  check("orbit-add-correct-namespace",
    foundation.lastIndexOf("namespace LychrelCertificates",oi)>foundation.lastIndexOf("end LychrelCertificates",oi),
    "LychrelCertificates.orbit_add");
  const digits=n=>n.toString().split("").reverse().map(Number);
  function fromDigits(ds){let n=0n;for(let i=ds.length-1;i>=0;i--)n=n*10n+BigInt(ds[i]);return n;}
  function reverseDivision(n){let r=0n;while(n>0n){r=10n*r+n%10n;n/=10n;}return r;}
  const reverseString=n=>BigInt(n.toString().split("").reverse().join(""));
  function word(ds){return ds.map((d,i)=>d+ds[ds.length-1-i]);}
  function emission(q){const c=[0],o=[];for(let i=0;i<q.length;i++){const s=q[i]+c[i];o.push(s%10);c.push(Math.floor(s/10));}return{c,o};}
  function state(n){const ds=digits(n),q=word(ds),e=emission(q);return{integer:n.toString(),width:ds.length,digits:ds,q,c:e.c,overflow:e.c[q.length]};}
  function nextFolded(q){const {c,o}=emission(q);const ds=c[q.length]===0?o:o.concat([c[q.length]]);return{digits:ds,q:word(ds),carry:c};}
  const histories=[],unique=[],map=[],edgeSuccessors=new Set();
  let numericSteps=0,certificatePairs=0,edgeSites=0;
  for(let gi=0;gi<3;gi++){
    const group=D.results[gi];eq("group-"+gi+"-six-profiles",group.targets.length,6);
    for(let ti=0;ti<6;ti++){
      const index=6*gi+ti,target=group.targets[ti],w=target.witness,prior=P.histories[index];
      const id="model-"+String(index).padStart(2,"0");
      eq(id+"-prior-input-index",prior.input_index,index);
      eq(id+"-same-v",prior.same_v,w.v);
      eq(id+"-prefix-group",prior.retained_prefix,group.prefix);
      eq(id+"-conditional-A11",w.A[w.v],11);
      eq(id+"-original-clock",w.clocks,[0,0,1,1,1]);
      for(const label of ["H","G","F","A","E","D"]){
        const s=prior.states.find(x=>x.label===label);
        eq(id+"-prior-"+label+"-exact-word",s.columns,w[label]);
      }
      const old=prior.states.find(x=>x.label==="D");
      const start=BigInt(old.integer);
      eq(id+"-current-decimal-value",fromDigits(old.digits_least_significant_first).toString(),old.integer);
      eq(id+"-current-digit-width",digits(start).length,old.width);
      eq(id+"-current-column-realization",word(digits(start)),w.D);
      eq(id+"-current-prefix",w.D.slice(0,6),[1,7,15,11,6,14]);
      const states=[];let n=start;
      for(let step=0;step<=7;step++){
        const s=state(n);states.push(s);
        const sid=id+"-step-"+step;
        eq(sid+"-digit-value",fromDigits(s.digits).toString(),s.integer);
        check(sid+"-decimal-digits",s.digits.every(x=>Number.isInteger(x)&&0<=x&&x<=9),s.width);
        check(sid+"-canonical-leading-digit",s.digits[s.width-1]>0,s.digits[s.width-1]);
        check(sid+"-column-bounds-symmetry",s.q.every((x,i)=>x<=18&&x===s.q[s.width-1-i]),s.width);
        check(sid+"-center-parity",s.width%2===0||s.q[(s.width-1)/2]%2===0,s.width);
        eq(sid+"-initial-carry",s.c[0],0);
        check(sid+"-all-carries-bits",s.c.every(x=>x===0||x===1),s.c);
        const r=reverseDivision(n);
        eq(sid+"-independent-numeric-reversal",r.toString(),reverseString(n).toString());
        if(step<7){
          const next=n+r,fold=nextFolded(s.q),nd=digits(next);
          eq(sid+"-folded-digits-match-numeric-addition",fold.digits,nd);
          eq(sid+"-folded-width",nd.length,s.width+s.overflow);
          eq(sid+"-next-column-realization",fold.q,word(nd));
          eq(sid+"-column-balance-every-index",
            s.q.map((x,i)=>x+s.c[i]),
            fold.digits.slice(0,s.width).map((x,i)=>x+10*s.c[i+1]));
          n=next;numericSteps++;
        }
      }
      const L=states[0].width,E=L-1,U=states[0].q,Q=states[3].q,S=states[4].q,Z=states[5].q,W=states[6].q;
      const qc=states[3].c,sc=states[4].c,zc=states[5].c;
      const clock=states.slice(0,6).map(x=>x.overflow);
      eq(id+"-current-six-clock",clock,[0,0,0,1,0,0]);
      eq(id+"-Q-width",Q.length,L);
      eq(id+"-S-Z-W-widths",[S.length,Z.length,W.length],[L+1,L+1,L+1]);
      eq(id+"-U10",U[10],9);
      check(id+"-Q5-misses-required16",Q[5]===14||Q[5]===15,Q[5]);
      check(id+"-Q11-misses-required9",Q[11]!==9,Q[11]);
      check(id+"-seventh-step-nonpalindrome",
        reverseDivision(BigInt(states[7].integer)).toString()!==states[7].integer,
        {n:states[7].integer,reverse:reverseDivision(BigInt(states[7].integer)).toString()});
      eq(id+"-W-first",W[0],9);
      eq(id+"-W-overflow",states[6].overflow,0);
      const firstW=W.findIndex(x=>x>9);
      check(id+"-uniform-W-smallness-fails",firstW>=0&&firstW<L,{index:firstW,value:W[firstW]});
      const adjacent=[],certificates=[],qNines=[];
      for(let s=0;s<L;s++){
        const prev=Math.max(0,s-1),edge=Q[prev]===9&&[10,11,14].includes(Q[s]);
        check(id+"-no-necessary-exit-edge-"+s,!edge,{selected:s,previous:Q[prev],current:Q[s]});
        if(edge)adjacent.push(s);
        if(Q[s]===9){qNines.push(s);if(s+1<L)edgeSuccessors.add(Q[s+1]);}
        for(let k=0;k<=s;k++){
          const earlier=Q.slice(k,s).every(x=>x===9);
          const certificate=k<=s&&s<L&&[10,11,14].includes(Q[s])&&Q[prev]===9&&
            qc[s]===0&&qc[L-prev]===1&&sc[s]===1&&sc[L+1-s]===0&&
            zc[s]===1&&zc[L+1-s]===0&&earlier;
          if(certificate)certificates.push({k,selected:s});
          certificatePairs++;
        }
        edgeSites++;
      }
      eq(id+"-complete-selected-candidates",certificates,[]);
      check(id+"-selected-equals-E-covered",E===L-1&&E>=0&&E<L,{E,Q_E:Q[E],Q_previous:Q[E-1]});
      check(id+"-later-width-thirty-fails",L<30,L);
      const centered=[];for(let x=13;x<L;x++)if(x<Math.floor((E-1)/2))centered.push(x);
      eq(id+"-later-x-room-has-no-index",centered,[]);
      let ui=unique.findIndex(x=>x.current_integer===old.integer);
      if(ui<0){ui=unique.length;unique.push({unique_index:ui,first_history_index:index,current_integer:old.integer,current_word:U,Q_word:Q,seventh_integer:states[7].integer,seventh_reverse:reverseDivision(BigInt(states[7].integer)).toString()});}
      eq(id+"-same-value-same-current-word",unique[ui].current_word,U);
      map.push(ui);
      histories.push({
        index,prefix_group:gi,target_index:ti,G_profile_index:prior.G_profile_index,G_triple:target.G_columns,
        v:w.v,L,E,unique_current_index:ui,current_integer:old.integer,current_prefix:U.slice(0,6),
        current_clock:clock,U10:U[10],Q5:Q[5],Q11:Q[11],
        seventh_palindrome:false,seventh_integer:states[7].integer,seventh_reverse:reverseDivision(BigInt(states[7].integer)).toString(),
        first_W_violation:{index:firstW,value:W[firstW]},Q_nine_indices:qNines,
        necessary_exit_edge_indices:adjacent,complete_selected_candidates:certificates,
        tested_start_selected_pairs:L*(L+1)/2,includes_selected_E:true,states
      });
    }
  }
  eq("eighteen-records-retained",histories.length,18);
  eq("nine-distinct-current-values",unique.length,9);
  eq("all-seven-forward-steps",numericSteps,126);
  eq("eighteen-to-nine-exact-map",map,[0,1,2,3,0,4,5,2,1,6,6,7,7,1,8,5,7,4]);
  const followers=[...edgeSuccessors].sort((a,b)=>a-b);
  eq("all-Q9-followers",followers,[0,1,3,5,12,15,18]);
  check("Q9-followers-disjoint-from-selected-exits",followers.every(x=>![10,11,14].includes(x)),followers);
  const valuesText="["+unique.map(x=>x.current_integer).join(",")+"]";
  const wordsText="["+unique.map(x=>"["+x.current_word.join(",")+"]").join(",\n   ")+"]";
  const C=inputs.construction;
  const fill=s=>s.split("@@VALUES@@").join(valuesText).split("@@WORDS@@").join(wordsText);
  const source=fill(C.source_template),audit=fill(C.audit_template);
  eq("constructed-source-exact-pin",pin(source),C.exact_expected_source);
  eq("constructed-audit-exact-pin",pin(audit),C.exact_expected_audit);
  eq("new-literal-imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
  eq("new-complete-public-count",(source.match(/^theorem /gm)||[]).length,3);
  eq("new-private-count",(source.match(/^private theorem /gm)||[]).length,1);
  eq("new-full-audit-examples",(audit.match(/^example/gm)||[]).length,3);
  eq("new-full-audit-axiom-queries",(audit.match(/^#print axioms /gm)||[]).length,3);
  check("no-hole-or-custom-axiom",!/\b(sorry|admit|native_decide|axiom|unsafe|partial)\b/.test(source),"Only standard kernel decision, structural definitions, exact API application.");
  for(const text of [source,audit]){
    check("options-"+pin(text).git_blob,
      ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>text.includes(x)),
      "Unchanged standard resource and scope options.");
  }
  check("source-selected-full-certificate-matches-actual",
    norm(source).includes(norm(actualCertificate.replace(/\bQ\b/g,"q"))),
    "Exactly the existing selected conjunction, including all six cuts and the earlier-nine prefix.");
  check("source-third-row-is-exact",
    source.includes("nextColumns (nextColumns (nextColumns u L) L) L"),
    "Three original-width nongrowing steps.");
  check("source-numeric-member-decisions-nine",
    source.slice(source.indexOf("theorem supplied_current_values"),source.indexOf("theorem actual_seven")).match(/\bdecide\b/g).length===9,
    "Only the nine distinct supplied finite values.");
  check("source-word-decisions-nine",
    source.slice(source.indexOf("private theorem supplied_current_words"),source.indexOf("theorem supplied_current_words_have_no_selected_certificate")).match(/\bdecide\b/g).length===9,
    "Only the nine distinct supplied finite words.");
  check("source-no-selected-uses-necessary-fields",
    source.includes("hSelected.2.1")&&source.includes("hSelected.2.2.1")&&source.includes("hSelected.2.2.2.1"),
    "Room, selected exit, and preceding Q9; no inferred witness.");
  check("source-orbit-transfer-exact-direction",
    source.includes("Eq.mp (congrArg Palindrome (LychrelCertificates.orbit_add 196 t 7)) hpal"),
    "Transfers hpal along orbit_add; no occurrence assertion.");
  const endpoints=C.endpoint_names.map((name,i)=>{
    const header=fill(C.header_templates[i]),expanded=fill(C.audit_type_templates[i]);
    check("public-header-"+name,source.includes(header+" := by"),header);
    check("expanded-full-audit-"+name,audit.includes(expanded+" := by"),expanded);
    check("complete-endpoint-call-"+name,audit.includes("exact "+C.module+"."+name+" "+C.endpoint_argument_names[i].join(" ")),C.endpoint_argument_names[i]);
    eq("endpoint-argument-count-"+name,C.endpoint_argument_names[i].length,C.public_arguments[i]);
    return{name,fully_qualified_name:C.module+"."+name,argument_names:C.endpoint_argument_names[i],
      argument_count:C.public_arguments[i],complete_public_header:header,complete_expanded_audit_type:expanded};
  });
  const meta={module:C.module,status:"SOURCE_ONLY_UNCOMPILED_CANDIDATE",full_endpoint_count:3,
    public_argument_counts:[2,2,5],imports:["P196.Foundations.LychrelDigitSums"],
    source:pin(source),audit:pin(audit),endpoints,
    scope:"Only the supplied finite set. No actual196 occurrence or global no-return theorem. The second endpoint is explicitly conditional on the future palindrome.",
    native:0};
  const findings=[
    "All eighteen supplied histories are retained; their current integers and words form nine distinct entries.",
    "The earlier conditional A(v)=11 and six G profiles are preserved as input custody, not rebuilt by a predecessor search.",
    "Every current word has prefix [1,7,15,11,6,14] and future clock 000100.",
    "The exact actual13 domain additionally requires Palindrome(orbit 196 (t+7)); each supplied current integer fails its corresponding seventh-step palindrome.",
    "The exact selected branch also needs Q5=16, U10=5 and Q11=9; all fixed histories miss these guards.",
    "The selected certificate retains k<=selected<L, the 10/11/14 exit, previous Q9, all six carry cuts, and the earlier-nine prefix.",
    "No fixed Q word has even the necessary adjacent Q9-to-10/11/14 pair.",
    "All allowed finite (k,selected) pairs, including selected=E and selected=0, were evaluated; none is a certificate.",
    "Selected=0 uses Nat subtraction, so its predecessor index is zero; this boundary was not omitted.",
    "Observed successors of Q9 are exactly 0,1,3,5,12,15,18.",
    "Uniform W-smallness fails at a displayed interior index in every history, so the accepted mirrored first-exit API's smallness hypothesis is unavailable.",
    "Each W word still has W0=9 and no overflow; these facts do not supply uniform smallness.",
    "The full13 later branch's width30 and centered x>=13 consequences are not met by the fixed widths25/27.",
    "Numeric reversal is checked independently by quotient/remainder and decimal-string reversal.",
    "Every forward numeric step is checked against the original folded carry recurrence, emitted digits, width and next column word.",
    "The new Lean source has only the accepted Foundation import; it neither recompiles nor re-proves the mirrored corridor.",
    "The finite source uses only nine explicit numeric and nine explicit current-word kernel decisions; compilation and performance remain pending.",
    "The actual196 corollary is conditional on the existing future palindrome and does not assert any supplied value occurs in that orbit.",
    "No older J/K ancestry, alternative history construction, arbitrary model-start identification, global contradiction, or recurrence claim is made.",
    "The precise remaining construction obligation is a complete compatible current/future word satisfying the retained branch guards and the SAME selected certificate, rather than only the older spatial frame."
  ];
  const observations={
    schema:"p196-conditional18-selected-obstruction-data-v1",status:"EXECUTED_FIXED_DATA_ONLY",
    source_status:"SOURCE_ONLY_UNCOMPILED_CANDIDATE",model_count:18,unique_current_count:9,
    numeric_forward_steps:numericSteps,finite_exit_sites:edgeSites,
    tested_start_selected_pairs:certificatePairs,all_current_clocks:"000100",
    complete_selected_certificate:actualCertificate,
    dataset:inputs.bodies.conditional18.git_blob,prior_numeric_review:inputs.bodies.prior_numeric_review.git_blob,
    actual_u13_admission:inputs.bodies.actual_u13_admission.git_blob,
    eighteen_to_nine:map,Q9_followers:followers,unique_current:unique,histories,
    limitations:findings.slice(15)
  };
  const report={
    schema:"p196-conditional18-selected-obstruction-author-data-report-v1",
    status:"PASS_DATA_SOURCE_PENDING_NATIVE",checks_passed:checks.length,checks_failed:0,
    findings_count:findings.length,findings,checks,
    input_pins:Object.fromEntries(Object.entries(inputs.bodies).map(([k,b])=>[k,{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob}])),
    source:pin(source),audit:pin(audit),endpoint_count:3,public_argument_counts:[2,2,5],
    model_count:18,unique_current_count:9,numeric_forward_steps:numericSteps,
    finite_exit_sites:edgeSites,tested_start_selected_pairs:certificatePairs,
    source_lookup:{actual_public_domain:actualDomain,actual_selected_certificate:actualCertificate,
      mirrored_selected_full_header:mirrorHeader,foundation_orbit_add:foundationSnippets[7]},
    compact_model_table:histories.map(h=>({
      index:h.index,prefix_group:h.prefix_group,target_index:h.target_index,G_profile_index:h.G_profile_index,
      G_triple:h.G_triple,current_unique:h.unique_current_index,L:h.L,current_integer:h.current_integer,
      clock:h.current_clock,U10:h.U10,Q5:h.Q5,Q11:h.Q11,first_W_violation:h.first_W_violation,
      selected_candidates:h.complete_selected_candidates,seventh_integer:h.seventh_integer,seventh_reverse:h.seventh_reverse
    })),
    execution:{kind:"Pure JavaScript DATA evaluation",native:0,host:0,provider_originals:0,refs:0,previous_model_search:0,
      source_only:true,independent_Lean_review:false}
  };
  const outputs={
    "ConditionalEighteenSelectedObstruction.lean.txt":source,
    "ImportedAudit.lean.txt":audit,
    "ENDPOINTS.json":JSON.stringify(meta,null,2)+"\n",
    "DATA_OBSERVATIONS.json":JSON.stringify(observations,null,2)+"\n",
    "AUTHOR_DATA_REPORT.json":JSON.stringify(report,null,2)+"\n"
  };
  return{report,observations,outputs,pins:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,pin(v)]))};
}
if(typeof module!=="undefined")module.exports={run};
