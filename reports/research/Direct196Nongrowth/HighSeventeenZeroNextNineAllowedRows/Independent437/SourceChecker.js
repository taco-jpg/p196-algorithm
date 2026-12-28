function reviewAllowedRows34Source(I,U) {
  const checks=[];
  const check=(name,value)=>checks.push({name,ok:!!value});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=(body,r,label)=>{
    const got=U.rawIdentity(U.utf8Encode(body,2097152));
    check(label+":bytes",got.bytes===r.bytes);
    check(label+":git",got.computed_git_blob===r.computed_git_blob);
    check(label+":sha256",got.sha256===r.sha256);
  };
  identity(I.author_input.body,I.author_input.record,"whole author input");
  identity(I.author_index.body,I.author_index.record,"whole author index");
  const A=JSON.parse(I.author_input.body), X=JSON.parse(I.author_index.body);
  for(const x of A.complete_bodies) identity(x.body,x.record,"complete "+x.role);
  identity(A.construction.body,A.construction.record,"whole construction");
  const rows=Object.fromEntries(A.complete_bodies.map(x=>[x.record.computed_git_blob,x]));
  const src=rows.f614bfba58dc01b7877ba17918a96e3fcf1d7574.body;
  const audit=rows["958c1436d31c7a492a70283b7bd5352f6ac67f2e"].body;
  const base=rows["0351b004b719b159ecd29e6f4cdb2b2048f4af2e"].body;
  const dtype=(b,n)=>{
    const marker="theorem "+n, p=b.indexOf(marker);
    if(p<0) throw Error("Missing declaration "+n);
    return b.slice(p+marker.length,b.indexOf(":= by",p)).trim();
  };
  const st=dtype(src,"high_seventeen_zero_next_nine_allowed_rows");
  const bt=dtype(base,"high_seventeen_zero_next_nine_correlated_rows");
  const split=t=>{const p=t.indexOf(" :\n");return {head:t.slice(0,p).trimEnd(),result:t.slice(p+3).trim()};};
  const sh=split(st),bh=split(bt);
  const args=h=>{
    const out=[];let depth=0,start=0;
    for(let i=0;i<h.length;i++){
      if(h[i]==="("){if(depth===0)start=i+1;depth++;}
      if(h[i]===")"){depth--;if(depth===0){const g=h.slice(start,i),k=g.indexOf(":");if(k<0)throw Error("Missing binder colon");out.push(...g.slice(0,k).trim().split(/\s+/));}}
    }
    if(depth!==0)throw Error("Unbalanced binders");return out;
  };
  const names="d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine".split(" ");
  check("parent literal 33 argument names",same(args(bh.head),names));
  check("selected literal 34 argument names",same(args(sh.head),[...names,"hNextResidue"]));
  check("exact original33 binder prefix",sh.head===bh.head+"\n    (hNextResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3)");
  const at=audit.slice(audit.indexOf("example\n")+7,audit.indexOf(":= by")).trim();
  check("whole audit type equals whole selected theorem type",at===st);
  check("exact full34 audit call",audit.includes("\n    "+[...names,"hNextResidue"].join(" ")+"\n"));
  check("one unchanged parent call",(src.match(/HighSeventeenZeroNextNineRows\.high_seventeen_zero_next_nine_correlated_rows/g)||[]).length===1);
  check("parent receives all original33 only",src.includes("\n      "+names.join(" ")+"\n"));
  check("one selected import",src.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows");
  check("three opaque scalar helpers",(src.match(/^private theorem /gm)||[]).length===3);
  check("A8 exclusion takes only residue3",src.includes("small_allowed_next_nine (s (i+1)) hSnCases hNextResidue.2"));
  check("A9 offset supplies qnext17",src.includes("small_next_plus_eight (q (i+1)) (s (i+1)) hOffset hSn"));
  check("C exclusion takes both next residues",src.includes("(small_next_two_three_impossible (s (i+1)) hSn hNextResidue.1 hNextResidue.2)"));
  check("B branch retained directly",src.includes("  · exact Or.inr hB\n"));
  check("V low and current guard retained",src.includes("  refine ⟨hVLow,hGuard,?_⟩"));
  check("A correlated V values retained",src.includes("      · exact Or.inr hNine\n      · exact hAllowed\n"));
  const ps=src.slice(src.indexOf("theorem high_seventeen_zero_next_nine_allowed_rows"));
  check("no public omega or unfold",!/\b(?:omega|unfold)\b/.test(ps));
  check("no admitted proof or unsafe shortcut",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
  check("source and audit axiom requests present",src.includes("#print axioms high_seventeen_zero_next_nine_allowed_rows")&&audit.includes("#print axioms P196.Direct196Nongrowth.HighSeventeenZeroNextNineAllowedRows.high_seventeen_zero_next_nine_allowed_rows"));
  check("explicit source-only qualification",src.includes("SOURCE_ONLY_UNCOMPILED")&&src.includes("makes no claim"));
  const C=JSON.parse(A.construction.body);
  check("two creation pairs",C.pairs.length===2&&C.creation_pairs===2&&C.stages===2&&C.positions===2);
  for(let i=0;i<C.pairs.length;i++){
    const p=C.pairs[i];
    identity(p.before.body,p.before.record,"creation before "+i);
    identity(p.after.body,p.after.record,"creation after "+i);
    check("empty prior body "+i,p.before.body==="");
    check("complete offset-zero creation "+i,p.span.byte_offset===0&&p.span.old_bytes===0&&p.span.new_bytes===p.after.record.bytes);
    check("selected after identity "+i,p.after.body===(i===0?src:audit));
  }
  check("no parent source mutation",C.parent_source_modified===false&&C.parent_audit_modified===false);
  check("author source/audit pins unchanged",A.selected.source.computed_git_blob==="f614bfba58dc01b7877ba17918a96e3fcf1d7574"&&A.selected.audit.computed_git_blob==="958c1436d31c7a492a70283b7bd5352f6ac67f2e");
  check("index selects identical source/audit",same(A.selected,X.selected));
  check("original body guard permits residue2 with zero inlet",rows.a10df83304707039c299ff7737d31a057e5f1749.body.includes("(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)"));
  return {schema:"p196-allowed-rows34-independent-source-checks-v1",status:checks.every(x=>x.ok)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks,operations:{lean:0,native:0,actual:0,decoder:0,original_acquisitions:0,old_gate_replays:0},check_count:checks.length};
}
