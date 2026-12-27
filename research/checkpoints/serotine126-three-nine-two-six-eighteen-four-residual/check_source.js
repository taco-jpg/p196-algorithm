function checkSource(I,U) {
  const checks=[];
  const ck=(name,ok,details)=>checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});
  const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b));
  function decl(t,n) {
    const m=[...t.matchAll(/^(?:private )?(?:def|theorem|structure) ([A-Za-z0-9_]+)\b/gm)];
    const i=m.findIndex(x=>x[1]===n);
    return i<0?null:t.slice(m[i].index,m[i+1]?.index??t.length);
  }
  function balanced(t) {
    const stack=[],closer={")":"(","]":"[","}":"{"};
    for(const c of t) {
      if("([{".includes(c))stack.push(c);
      else if(c in closer&&stack.pop()!==closer[c])return false;
    }
    return stack.length===0;
  }
  const C=I.candidate,A=I.api;
  eq("complete source pin",U.pin(C.source),C.source_pin);
  eq("complete audit pin",U.pin(C.audit),C.audit_pin);
  eq("API source pin",A.source,C.source_pin);
  eq("API audit pin",A.audit,C.audit_pin);
  eq("exact direct imports",[...C.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),A.direct_imports);
  eq("imports alias",A.imports,A.direct_imports);
  ck("Foundation and existing Global only",A.direct_imports.length===2&&A.direct_imports[1].endsWith(".Actual196OuterOneGlobal"));
  ck("sole declared namespace",C.source.includes("namespace "+C.module+"\n")&&C.source.endsWith("end "+C.module+"\n"));
  ck("autoImplicit false",C.source.includes("set_option autoImplicit false"));
  ck("no placeholders or extra axioms",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s)/m.test(C.source));
  eq("thirteen literal donor declarations",C.donors.length,13);
  const sourceRebuilt=C.preamble+C.donors.map(x=>x.text).join("")+C.growing+C.publics.map(x=>"theorem "+x.name+x.type+x.proof).join("")+C.footer;
  eq("entire source assembly",sourceRebuilt,C.source);
  for(const [key,D] of Object.entries(I.donor_sources)) {
    eq("donor complete source "+key,U.pin(D.text),D.pin);
    eq("donor acceptance pin "+key,U.pin(D.acceptance_text),D.acceptance_pin);
    const R=JSON.parse(D.acceptance_text),r=R.accepted.find(x=>x.module===D.module);
    ck("actual accepted module "+key,!!r);
    ck("zero receipt failures "+key,R.checks_failed===0);
    ck("accepted three stages "+key,!!r&&r.stage_receipts.length===3);
    eq("accepted source SHA "+key,r?.source_sha256,D.pin.sha256);
    eq("accepted source bytes "+key,r?.source_bytes,D.pin.bytes);
  }
  for(const D of C.donors) {
    eq("literal donor "+D.name,decl(I.donor_sources[D.origin].text,D.name),D.text);
    eq("candidate donor "+D.name,decl(C.source,D.name),D.text);
  }
  eq("Global complete source pin",U.pin(I.global_provider.source),I.global_provider.pin);
  eq("Global saved intake pin",U.pin(I.global_provider.acceptance_text),{bytes:I.global_provider.acceptance_origin.bytes,sha256:I.global_provider.acceptance_origin.sha256,git_blob_sha1:I.global_provider.acceptance_origin.git_blob_sha1});
  const GR=JSON.parse(I.global_provider.acceptance_text);
  ck("Global saved intake success",GR.checks_failed===0);
  const GM=GR.modules.find(x=>x.module===I.global_provider.module);
  ck("Global exact module retained",!!GM);
  ck("Global literal full5 type",I.global_provider.arguments.length===5&&I.global_provider.raw_type.includes("columnSum d W 1 ≤ 10"));
  ck("Global requires no positive clock",!I.global_provider.raw_type.includes("0 < t"));
  ck("Global requires no width guard",!I.global_provider.raw_type.includes("4 ≤ W"));
  eq("Foundation complete source pin",U.pin(I.foundation.text),I.foundation.pin);
  ck("Foundation literal numeric bound",I.foundation.text.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by"));
  const publics=[...C.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
  const examples=[...C.audit.matchAll(/^example\b/gm)];
  eq("two public endpoints",publics.length,2);
  eq("two full imported examples",examples.length,2);
  eq("sole full audit import",[...C.audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[C.module]);
  ck("audit explicit namespace opens",C.audit.includes("open DecimalDigits FoldedDecimal Lychrel196\n"));
  ck("audit explicit autoImplicit false",C.audit.includes("set_option autoImplicit false\n"));
  ck("audit explicit async false",C.audit.includes("set_option Elab.async false\n"));
  eq("full type count",A.full_type_count,2);
  for(let i=0;i<publics.length;i++) {
    const P=C.publics[i],F=C.module+"."+P.name,m=publics[i],raw=C.source.slice(m.index+m[0].length,C.source.indexOf(":=",m.index));
    const am=examples[i],araw=C.audit.slice(am.index+am[0].length,C.audit.indexOf(":=",am.index));
    eq("literal source type "+P.name,raw,P.type);
    eq("literal audit type "+P.name,araw,P.type);
    eq("complete raw source map "+P.name,A.raw_public_types[F],raw);
    eq("complete raw audit map "+P.name,A.raw_expanded_types[F],araw);
    eq("complete trimmed source map "+P.name,A.full_public_types[F],raw.trim());
    eq("complete trimmed audit map "+P.name,A.full_expanded_types[F],araw.trim());
    eq("raw type pin "+P.name,U.pin(raw),A.raw_type_pins[F]);
    eq("trimmed type pin "+P.name,U.pin(raw.trim()),A.trimmed_type_pins[F]);
    ck("balanced full type "+P.name,balanced(raw));
    const binders=raw.slice(0,raw.indexOf("\n    7 ≤ W"));
    const names=[...binders.matchAll(/\(([^:()]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
    eq("all nine binder names "+P.name,names,C.callers);
    eq("caller order map "+P.name,A.argument_order[F],C.callers);
    eq("caller count "+P.name,A.explicit_argument_counts[F],9);
    ck("full direct FQN caller "+P.name,C.audit.includes(":= "+F+" "+C.callers.join(" ")));
    ck("source axiom command "+P.name,C.source.includes("#print axioms "+P.name+"\n"));
    ck("audit axiom command "+P.name,C.audit.includes("#print axioms "+F+"\n"));
    ck("positive actual-clock premise "+P.name,raw.includes("(hk : 0 < k)"));
    ck("width-four caller "+P.name,raw.includes("(hW : 4 ≤ W)"));
    ck("no fourth-column caller "+P.name,!binders.includes(" W 3"));
    ck("width-seven conclusion "+P.name,raw.includes("7 ≤ W ∧"));
    ck("no unsupported exclusion "+P.name,!raw.trim().endsWith("False"));
  }
  const p=C.publics[0],q=C.publics[1];
  ck("first exact actual time",p.type.includes("Canonical (orbit 196 (k-1)) r W"));
  ck("first complete emitted-column join",p.type.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum r W) W i = columnSum d W i"));
  ck("first retained wrap",p.type.includes("= [1,9,11]"));
  ck("first exact low cuts",p.type.includes("= [0,0,0,1]"));
  ck("first exact reflected cuts",p.type.includes("= [0,1,1,0]"));
  ck("Global uses SAME predecessor",p.proof.includes("(k-1) r L hprev hp0"));
  ck("Global selects low2 zero",p.proof.includes("have hl2 : carry (columnSum r L) 2 = 0"));
  ck("no premature second wrap deletion",p.proof.includes("ng_0_1_9")&&p.proof.indexOf("ng_0_1_9")<p.proof.indexOf("have hglobal"));
  ck("width-four reflection",p.proof.includes("have hi : W-1-1 = 2"));
  ck("width-five odd-center proof",p.proof.includes("ha.2.2.2.2 2")&&p.proof.includes("rw [hp2] at hcenter"));
  ck("width-six exact carry index",p.proof.includes("have hsame : carry (columnSum r L) 3 = 0"));
  ck("typed width-six contradiction",p.proof.includes("have hbad : (1 : Nat) = 0 := hl3n.symm.trans hsame"));
  ck("first width transport preserves source row",p.proof.includes("simpa only [hwidth] using hprev")&&p.proof.includes("simpa only [hwidth] using hcols"));
  ck("new growing proof retains old-second bound",C.growing.includes("have hx := ha.2.2.1 1"));
  ck("new growing proof retains both carry bounds",C.growing.includes("have hu :=")&&C.growing.includes("have hv :="));
  ck("new growing proof keeps SAME quotient",C.growing.includes("htrans.symm.trans hu0")&&C.growing.includes("htrans.symm.trans hu1"));
  ck("new growing proof retains second6 and15",C.growing.includes("have hp1 : p 1 = 6")&&C.growing.includes("have hp1 : p 1 = 15"));
  ck("new growing proof actual delayed emission",C.growing.includes("growing_emission p L 2"));
  ck("new growing proof delayed lower bound",C.growing.includes("have hdelayed : 5 ≤ (p 1 + carry p (L-2))%10"));
  ck("second exact current prefix",q.type.includes("(h0 : columnSum d W 0 = 6)")&&q.type.includes("(h1 : columnSum d W 1 = 18)")&&q.type.includes("(h2 : columnSum d W 2 = 4)"));
  ck("second retains both actual clocks",q.type.includes("Canonical (orbit 196 (k-1)) r W")&&q.type.includes("Canonical (orbit 196 (k-2)) s W"));
  ck("second first complete join",q.type.includes("nextColumns (columnSum r W) W i = columnSum d W i"));
  ck("second next complete join",q.type.includes("nextColumns (columnSum s W) W i = columnSum r W i"));
  ck("second intermediate exact prefix",q.type.includes("= [3,9,2]"));
  ck("second final exact prefix",q.type.includes("= [1,9,11]"));
  ck("second first low/reflected zero cuts",q.type.split("= [0,0,0,0]").length===3);
  ck("second final cuts",q.type.includes("= [0,0,0,1]")&&q.type.includes("= [0,1,1,0]"));
  ck("second earlier clock from accepted full numeric API",q.proof.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&q.proof.includes("have hkprev : 0 < k-1"));
  ck("second numeric width binds same current numeral",q.proof.includes("decimalLength_of_canonical (orbit 196 k) d W hcanon")&&q.proof.includes("decimalLength_of_canonical (orbit 196 k) e V he"));
  ck("second exact clock normalization",q.proof.includes("have hclock : k-1-1 = k-2"));
  ck("second direct public SAME row application",q.proof.includes("(k-1) L r hkprev hprev hL hp0 hp1 hp2"));
  ck("second grows excluded by accepted helper",q.proof.includes("growing_small_second_bound")&&q.proof.includes("L 6 ha"));
  ck("second reuses generic NG three times",q.proof.split(":= ng_zero_zero").length===4);
  ck("sixteen returned SAME fields",q.proof.match(/refine ⟨by omega,r,s,([^\n]+)⟩/)?.[1].split("?_").length-1===16);
  const W=I.witness;
  const value=d=>d.reduce((s,x,i)=>s+x*10**i,0);
  const column=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const carries=v=>{const a=[0];for(const x of v)a.push(Math.floor((x+a[a.length-1])/10));return a;};
  const emitted=(v,c)=>v.map((x,i)=>(x+c[i])%10);
  eq("one fixed witness initial integer",value(W.digits),W.current_integer);
  eq("one fixed witness first integer",value(W.next_digits),W.next_integer);
  eq("one fixed witness second integer",value(W.second_next_digits),W.second_next_integer);
  eq("one fixed witness first complete columns",column(W.digits),W.column_rows[0]);
  eq("one fixed witness second complete columns",column(W.next_digits),W.column_rows[1]);
  eq("one fixed witness third complete columns",column(W.second_next_digits),W.column_rows[2]);
  eq("one fixed witness first complete carries",carries(W.column_rows[0]),W.first_carries);
  eq("one fixed witness second complete carries",carries(W.column_rows[1]),W.second_carries);
  eq("one fixed witness first complete digit output",emitted(W.column_rows[0],W.first_carries),W.next_digits);
  eq("one fixed witness second complete digit output",emitted(W.column_rows[1],W.second_carries),W.second_next_digits);
  for(let i=0;i<W.three_correlated_ng_cells.length;i++) {
    const [x,l,h,y,a,b]=W.three_correlated_ng_cells[i];
    ck("single retained cell "+i,x<=18&&a<=1&&b<=1&&a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b);
  }
  ck("witness never claims actual196",W.actual196_claim===false&&W.exhaustive_search===false);
  ck("novelty bounded and explicit",I.novelty.fresh_complete_issue_comments===207&&I.novelty.bounded_negative_lookup_not_exhaustive===true);
  ck("no general graph closure inferred",I.roles.graph_scope.includes("not an exhaustive"));
  for(const [name,n] of Object.entries(I.activity))eq("activity "+name,n,0);
  ck("no native or parse acceptance inferred",A.native_acceptance===false&&A.lean_parse_verified===false);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-r126-three-nine-two-six-eighteen-four-static-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed,scope:"Pure source/API/hash/provenance and one explicit local witness only; no Lean parsing, proof execution, scalar census or native acceptance."};
}
