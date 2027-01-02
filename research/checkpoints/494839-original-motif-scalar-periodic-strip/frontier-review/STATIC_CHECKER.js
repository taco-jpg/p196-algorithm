function checkPeriodicStripBody(I,H){
  const checks=[],findings=[];
  const ck=(name,ok,detail=null)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({name,detail});};
  const eq=(name,a,b)=>ck(name,H.equal(a,b),{actual:a,expected:b});
  for(const [k,v] of Object.entries(I)){eq("whole identity "+k,H.textPin(v.raw),v.pin);}
  const S=I.SOURCE.raw,D=I.DRIVER.raw,W=JSON.parse(I.WORK.raw);
  const C=I.COMMON.raw,T=I.STRIP.raw,O=I.OLDSTRIP.raw,P=I.COLUMNS.raw,F=I.FINITE.raw;
  const V=JSON.parse(I.INVERSE.raw),A=JSON.parse(I.AUTHORITY.raw);
  eq("source/work",S,W.full_source_utf8);eq("driver/work",D,W.full_driver_utf8);
  eq("source pin",I.SOURCE.pin,W.source);eq("driver pin",I.DRIVER.pin,W.driver);
  const decls=H.contractDeclarations(S),names=decls.map(r=>r.name);
  eq("declaration order",names,["mod_successor_index","folded_successor","scalar_legal_finite_return_periodic_strip"]);
  eq("private declarations",decls.filter(r=>r.private).length,2);
  const start=S.indexOf("theorem scalar_legal_finite_return_periodic_strip\n");
  const end=S.indexOf(" := by",start),header=S.slice(start,end);
  eq("complete six-let header",header,W.full_public_header);
  eq("complete quantified type",H.typeFromHeader(header),W.full_public_quantified_type);
  eq("six result lets",(header.match(/^\s+let /gm)||[]).length,6);
  ck("driver full example",D.includes("example : "+W.full_public_quantified_type+" :=\n  @P196.OriginalMotifScalarPeriodicStrip.scalar_legal_finite_return_periodic_strip"));
  eq("source audit",(S.match(/^#print axioms .+$/gm)||[]),["#print axioms scalar_legal_finite_return_periodic_strip"]);
  eq("driver audit",(D.match(/^#print axioms .+$/gm)||[]),["#print axioms P196.OriginalMotifScalarPeriodicStrip.scalar_legal_finite_return_periodic_strip"]);
  eq("counts",W.counts,{declarations:3,private_declarations:2,public_types:1,audits:1});
  eq("direct imports",S.match(/^import .+$/gm),["import P196.OriginalMotifScalarSynchronizedStrip","import P196.OriginalMotifScalarFiniteReturn"]);
  ck("no admission tokens",!/\b(sorry|admit|native_decide|axiom)\b/.test(H.maskLean(S)));
  for(const clause of [
    "(S p : Nat) (hS : 0<S) (hp : 0<p)","(h : ∀ t, t<p → LegalScalarBoundary","(hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0)",
    "let M := grownMiddle g 7","let W := fun t => S+M t+S","let G := fun t => g (t%p)","let delta := fun t => d (t%p)",
    "∃ A B L H D : Nat → Nat → Nat","A i t=e (t%p) i","B i t=e (t%p) (W (t%p)-1-i)",
    "L i t=carry (q (t%p)) i","H i t=carry (q (t%p)) (W (t%p)-i)",
    "D i t=(if i=0 then 1 else output (q (t%p)) (W (t%p)-i))",
    "(∀ i, i≤S → ∀ t,","(∀ i, i<S → ∀ t,","(∀ t, L 0 t=0 ∧ H 0 t=G t ∧ D 0 t=1)",
    "L (i+1) t=(A i t+B i t+L i t)/10","H i t=(A i t+B i t+H (i+1) t)/10",
    "A i (t+1)=(A i t+B i t+L i t)%10","D (i+1) t=(A i t+B i t+H (i+1) t)%10",
    "B i (t+1)=(if G t=1 then D i t else D (i+1) t)"
  ])ck("full type clause "+clause,header.includes(clause));
  for(const z of ["A","B","L","H","D"])ck("joint periodicity "+z,header.includes(z+" i (t+p)="+z+" i t"));
  const wrap=S.slice(S.indexOf("  have hwrap"),S.indexOf("  have hmiddle"));
  ck("digit-only seam",wrap.includes("A0 i p=A0 i 0 ∧ B0 i p=B0 i 0")&&!/\b(?:L0|H0|D0)\b/.test(wrap));
  ck("separate endpoint widths",wrap.includes("packed_outer_pair S (N p)")&&wrap.includes("packed_outer_pair S (N 0)"));
  ck("both endpoint cap digits",wrap.includes("hpair.1")&&wrap.includes("hpair.2")&&wrap.includes("hzero.1.symm")&&wrap.includes("hzero.2.symm"));
  for(const fragment of [
    "(t%p+1)%p=(t+1)%p","rw [Nat.add_mod t 1 p,Nat.add_mod (t%p) 1 p,Nat.mod_mod]",
    "have ht : t%p<p := Nat.mod_lt t hp","by_cases hn : t%p+1<p","have he : t%p+1=p := by omega","rw [he,Nat.mod_self,hF]",
    "S p x y d g hp h hx hy hd","let N := grownMiddle G 7","have hNbound : ∀ t, 7≤N t",
    "have hNprefix (u : Nat) (hu : u≤p) : N u=M u","grownMiddle_periodic_prefix g 7 p u hu",
    "have hVprefix (u : Nat) (hu : u<p) : V u=W u","have hEprefix (u : Nat) (hu : u<p) : E u=e u",
    "have hQprefix (u : Nat) (hu : u<p) : Q u=q u","rw [hNprefix u (by omega),Nat.mod_eq_of_lt hu]",
    "common_depth_terminal S X Y delta G hS he t","if_neg (show S≠0 by omega)",
    "packed_legal_edge_columns S (N t)","change carry (Q t) (V t-0)=G t",
    "have hu : t%p<p := Nat.mod_lt t hp","rw [hm] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩",
    "simpa only [D,delta,mod_successor_index] using hd'","packed_strip_cell S X Y delta G hS he i (by omega)",
    "hc.1 (t%p)","hc.2 (t%p)","folded_successor p hp (A0 i) (hwrap i (by omega)).1 t",
    "folded_successor p hp (B0 i) (hwrap i (by omega)).2 t","exact haNext.trans ha'","exact hbNext.trans hb''"
  ])ck("proof interface "+fragment,S.includes(fragment));
  for(const z of ["A","B","L","H","D"])ck("same sampled phase "+z,S.includes("let "+z+" := fun i t => "+z+"0 i (t%p)"));
  for(const [label,raw,names] of [
    ["Finite",F,["scalar_legal_finite_return_periodic","grownMiddle_periodic_prefix"]],
    ["Columns",P,["packed_legal_edge_columns","packed_outer_pair"]],
    ["Common",C,["common_depth_terminal"]],
    ["Strip",T,["packed_strip_cell","packed_synchronized_strip"]]
  ]){const rows=H.contractDeclarations(raw);for(const n of names)eq(label+" exact supplier name "+n,rows.filter(r=>r.name===n).length,1);}
  ck("finite original seam",F.includes("(hx : x p = x 0)")&&F.includes("(hy : y p = y 0)")&&F.includes("(hd : d p = d 0)"));
  ck("finite prefix endpoint coverage",F.includes("t ≤ p")&&F.includes("grownMiddle (fun j => g (j%p))"));
  ck("outer digit width bound",P.includes("(hM : 7≤M)")&&P.includes("(hi : i≤S+1)"));
  ck("strip exact adjoining carries",T.includes("carry (q t) (W t-(i+1))")&&T.includes("carry (q t) (i+1)"));
  ck("strip source-phase delayed output",T.includes("if i+1=0 then 1 else output (q t) (W t-(i+1))"));
  ck("common true terminal pair",C.includes("carry q S")&&C.includes("carry q (W t-S)")&&C.includes("output q (W t-S)"));
  eq("pending common source",I.COMMON.pin,W.pending_parents.common_depth);
  eq("pending strip source",I.STRIP.pin,W.pending_parents.synchronized_strip);
  eq("pending strip original",I.OLDSTRIP.pin,W.pending_parents.strip_original);
  eq("pending strip inverse",I.INVERSE.pin,W.pending_parents.strip_deletion_inverse);
  eq("strip inverse original",V.original,I.OLDSTRIP.pin);eq("strip inverse successor",V.candidate,I.STRIP.pin);
  const r=V.replacement;
  eq("strip one deletion",r.after,"");eq("strip before slice",O.slice(r.offset,r.offset+r.before.length),r.before);
  eq("strip full forward",O.slice(0,r.offset)+r.after+O.slice(r.offset+r.before.length),T);
  eq("strip full reverse",T.slice(0,r.offset)+r.before+T.slice(r.offset+r.after.length),O);
  eq("strip uncompiled status",V.status,"SOURCE_ONLY_UNCOMPILED_NOT_MEASURED_COMPILER_ERROR");
  eq("qualified finite pin",I.FINITE.pin,W.qualified_parent.source);
  eq("authority pin",I.AUTHORITY.pin,W.qualified_parent.authority.providers);
  eq("actual233 count",A.providers.length,233);
  const qr=A.providers.filter(r=>r.module===W.qualified_parent.module);
  eq("finite unique owner",qr.length,1);eq("finite qualified source",qr[0].source,I.FINITE.pin);
  eq("finite status",qr[0].status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
  eq("finite three public types",qr[0].public_types,3);
  eq("finite object pin",qr[0].object.git_blob,"f47919f40ac2d8499df981d6c28a2612711bcee0");
  for(const [k,v] of Object.entries(W.verification))if(k!=="source_saved")eq("recorded zero "+k,v,0);
  return {schema:"P196_PERIODIC_STRIP_BOUNDED_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,checks,findings,execution:{lean:0,graph_enumeration:0,native:0,original_endpoints:0,ref_mutations:0}};
}