function checkAuthor(I,H){
  const checks=[],ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),R=Object.fromEntries(I.references.map(r=>[r.alias,r]));
  for(const r of I.references)ck("whole-reference:"+r.alias,eq(H(r.text),r.pin));
  const J=a=>JSON.parse(R[a].text),S=R.source.text,A=R.audit.text,P=J("api"),C=J("construction"),V=J("provenance"),B=J("binding"),T=J("status");
  function dec(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],o={};for(let i=0;i<ms.length;i++){const m=ms[i],end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);let b=s.slice(m.index,end<0?s.length:end).trimEnd();b=b.replace(/\n\/--[\s\S]*$/,"").trimEnd();o[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:b};}return o;}
  function raw(d){const k=d.body.indexOf(d.name)+d.name.length,e=d.body.indexOf(":= by",k);if(e<0)throw Error("Missing proof "+d.name);return d.body.slice(k,e);}
  const D=dec(S),D1=dec(R.donor321326.text),D2=dec(R.donorEcc517.text),eps=P.endpoints;
  ck("source-pin",eq(H(S),{bytes:P.source.bytes,sha256:P.source.sha256,git_blob:P.source.git_blob}));
  ck("audit-pin",eq(H(A),{bytes:P.audit.bytes,sha256:P.audit.sha256,git_blob:P.audit.git_blob}));
  ck("current-module",P.module===I.identity.module);
  ck("declaration-count",Object.keys(D).length===45&&C.declaration_count===45);
  ck("complete-order",eq(Object.keys(D),C.ordered_declarations));
  ck("public-declaration-set",eq(Object.values(D).filter(d=>!d.private).map(d=>I.identity.module+"."+d.name),eps));
  ck("imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  ck("audit-single-import",eq([...A.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[P.module]));
  for(const text of [S,A])ck("strict-options:"+H(text).git_blob,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(t=>text.includes(t)));
  ck("no-placeholder",!(/\b(sorry|admit)\b|^axiom\s/m.test(S)));
  ck("std-by-cases",!(/\bby_contra\b/.test(S))&&S.includes("apply False.elim"));
  ck("no-failing-shared-carry-donor",!S.includes("two_eleven_growing_second_scalar"));
  ck("three-endpoints",eps.length===3&&P.full_type_count===3&&P.full_endpoint_count===3&&P.explicit_imported_types===3);
  ck("numeric-type-count",typeof P.explicit_imported_types==="number"&&P.explicit_imported_types_representation==="numeric-count");
  ck("representation",P.source_review_representation==="standard-endpoint-maps-trimmed");
  for(const [i,e] of eps.entries()){
    const n=e.split(".").pop(),r=raw(D[n]),args=P.argument_order[e];
    for(const f of ["raw_public_types","raw_expanded_types"])ck(f+":"+n,P[f][e]===r);
    for(const f of ["full_public_types","full_expanded_types"])ck(f+":"+n,P[f][e]===r.trim());
    ck("raw-bytes:"+n,H(r).bytes===I.expected_raw_bytes[i]);
    ck("audit-literal-type:"+n,A.includes("example"+r+":= by"));
    ck("explicit-caller:"+n,A.includes("exact "+e+" "+args.join(" ")));
    ck("caller-count:"+n,args.length===I.expected_callers[i]&&P.explicit_argument_counts[e]===args.length&&eq(P.audit_callers[e],{name:e,args}));
    ck("source-print:"+n,S.split("#print axioms "+e).length===2);
    ck("audit-print:"+n,A.split("#print axioms "+e).length===2);
  }
  ck("four-map-keys",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>eq(Object.keys(P[k]),eps)));
  ck("axiom-identity",eq(P.source_axiom_commands,eps)&&eq(P.audit_axiom_commands,eps)&&P.source_axiom_namespace===P.module);
  for(const k of ["reviewed_commit","source_commit","source_origin_commit","source_origin","audit_origin_commit","audit_commit","audit_origin"])ck("actual-origin:"+k,P[k]===I.identity.core&&typeof P[k]==="string");
  for(const side of ["source","audit"]){
    ck(side+"-alias-pin",P[side].commit===I.identity.core&&P[side+"_path"]===P[side].path&&P[side+"_origin_path"]===P[side].path&&P[side+"_sha256"]===P[side].sha256&&P[side+"_git_blob"]===P[side].git_blob);
    ck(side+"-actual-path",P[side].path.startsWith(I.identity.prefix+"/sources/")&&R[side].url.includes(I.identity.core+"/"+P[side].path));
  }
  ck("literal-donor-count",V.donors.length===23&&C.literal_donor_count===23);
  for(const d of V.donors){
    const before=d.source_commit==="321326e06d3ad70c938b2a9389c6959b9f3c1180"?D1:D2;
    ck("literal-donor:"+d.name,!!before[d.name]&&D[d.name].body===before[d.name].body&&D[d.name].body===d.literal_declaration&&eq(H(d.literal_declaration),d.pin));
  }
  ck("donor-genuine-current",J("donor-genuine").source_origin_commit==="321326e06d3ad70c938b2a9389c6959b9f3c1180"&&J("donor-genuine").status==="SOURCE_API_PASS_NATIVE_PENDING"&&eq(V.donor_genuine.sha256,R["donor-genuine"].pin.sha256));
  ck("new-declaration-count",C.new_declaration_count===22&&C.new_private_count===19&&C.new_public_count===3);
  for(const d of C.new_declarations)ck("new-declaration-pin:"+d.name,!!D[d.name]&&D[d.name].private===d.private&&eq(H(D[d.name].body),d.pin));
  const phys=D.admissible_one_six_thirteen_sixteen_incoming.body,actual=D.actual196_one_six_thirteen_sixteen_incoming.body,main=D.actual196_ten_thirteen_twelve_eighteen_four_predecessors.body;
  const fields=I.expected_main_fields;ck("all44-result-fields",fields.length===44&&eq(C.main_result_fields,fields)&&fields.every(f=>raw(D.actual196_ten_thirteen_twelve_eighteen_four_predecessors).includes(f)));
  const finalTuple=main.slice(main.lastIndexOf("  exact ⟨")+9).replace(/⟩$/,"").split(",").map(x=>x.trim());
  ck("main-complete-tuple-arity",finalTuple.length===58,{actual:finalTuple.length,expected:58});
  for(const [i,v]of ["p","q","r","s"].entries()){
    const clock="k-"+(i+1),w=v==="s"?"L":"W";
    ck("same-canonical:"+v,main.includes("Canonical (orbit 196 ("+clock+")) "+v+" "+w));
    ck("complete-join:"+v,main.includes("nextColumns (columnSum "+v+" "+w+") "+w+" i = columnSum "+["d","p","q","r"][i]+" W i"));
  }
  for(const [i,r]of I.expected_rows.entries()){
    const profile=D[["incoming_ten_thirteen_twelve_eighteen_profile","incoming_five_six_sixteen_eight_profile","incoming_two_thirteen_seven_fourteen_profile"][i]].body;
    ck("profile-vectors:"+r.v,profile.includes("= ["+r.prefix.join(",")+"]")&&profile.includes("= ["+r.low.join(",")+"]")&&profile.includes("["+r.high.join(",")+"]"));
    const saved=J("saved-diagnostics").stages[i][1];ck("saved-diagnostic-binding:"+r.v,saved.growing.length===0&&eq(saved.nongrowing,[{columns:r.prefix,low:r.low,high:r.high}]));
  }
  ck("physical-growth-exclusion",phys.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two")&&phys.includes("carry p L = 1"));
  ck("five-six-growth-upper",D.five_six_sixteen_forces_nongrowing.body.includes("five_six_delayed_third_upper a b hab hbb")&&D.five_six_sixteen_forces_nongrowing.body.includes("Nat.mod_lt (p 2+a)")&&D.five_six_sixteen_forces_nongrowing.body.includes("h2 : nextColumns p L 2 = 16"));
  ck("third-and-fourth-scalar-call",phys.includes("one_six_thirteen_third_scalar (p 2) a b c")&&phys.includes("one_six_thirteen_sixteen_fourth_scalar (p 3) b c t"));
  ck("full-terminal-family",phys.includes("[10,5+9*a,8+9*b,8+9*c]")&&phys.includes("[0,1,a,b,c]")&&phys.includes("[1,a,b,c,t]"));
  for(const guard of ["(L = 6 → b = c ∧ t = a)","(L = 7 → c = 0 ∧ t = b)","(L = 8 → t = c)"])ck("retained-guard:"+guard,phys.includes(guard)&&actual.includes(guard)&&main.includes(guard));
  ck("named-let-equalities",phys.includes("rcases hc01 with hzero | hone")&&!phys.includes("rcases hc01 with rfl"));
  ck("physical-length-reflections",phys.includes("have hcases : L = 4 ∨ L = 5")&&phys.includes("rw [hi,hp0,hp3] at hr")&&phys.includes("rw [hi,hp1,hp3] at hr"));
  ck("central-parity",phys.includes("ha.2.2.2.2 3")&&phys.includes("rw [hone] at hpar"));
  ck("explicit-index4-fit",main.includes("have h4W : 4 < W := by omega")&&["hjoinP 4 h4W","hjoinR 4 h4W","hjoinS 4 h4W"].every(x=>main.includes(x)));
  ck("width8-same-P",main.includes("low_zero_high_one_width_ne_eight (columnSum p W) W\n    hlowP.2.2.2.2 hhighP.2.2.2.2"));
  ck("fifth-bound-same-P",main.includes("ng_cell (columnSum p W) W 4 0 1 (columnSum d W 4)"));
  ck("width9-L8",main.includes("width_nine_predecessor_eight L W hLW h9")&&main.includes("growing_eight_middle_sixteen (columnSum s 8) c haS hcb hgS"));
  ck("width9-same-R-join",main.includes("have hR4 : columnSum r W 4 = 16 := (hjoinS 4 h4W).symm.trans hmiddle"));
  ck("width9-same-Q-cap",main.includes("column_le_nine_of_zero_high\n    (columnSum q W 4)")&&main.includes("rw [hhighQ.2.2.2.2] at hbackQ4"));
  ck("width9-same-R-cell",main.includes("ng_cell (columnSum r W) W 4 1 1 (columnSum q W 4)")&&main.includes("rw [hR4] at hcellR4")&&main.includes("ng_sixteen_one_one_lower (columnSum q W 4)"));
  ck("W7-retained",raw(D.actual196_ten_thirteen_twelve_eighteen_four_predecessors).includes("7 ≤ W ∧ W ≠ 8 ∧ W ≠ 9"));
  ck("clock-width-conditional",main.includes("fourth_clock_bounds k L W hL6 hLW hclockS")&&main.includes("(10 ≤ W → 15 ≤ k)"));
  ck("standalone-clock-width",actual.includes("7 ≤ W ∧ 6 ≤ k")&&actual.includes("first_clock_six k L hL6 hclock"));
  const cm=J("core-metadata"),bm=J("binding-metadata"),diff=J("core-diff");
  ck("actual-core-tree-parent",cm.sha===I.identity.core&&cm.tree.sha===I.identity.tree&&eq(cm.parents.map(p=>p.sha),[I.identity.parent]));
  ck("actual-binding-tree-parent",bm.sha===I.identity.binding&&bm.tree.sha===I.identity.binding_tree&&eq(bm.parents.map(p=>p.sha),[I.identity.core]));
  ck("only-seven-new-core-files",diff.files.length===7&&diff.files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/")));
  ck("binding-core-source",B.source_core===I.identity.core&&B.source_tree===I.identity.tree&&eq(B.source,P.source)&&eq(B.audit,P.audit)&&B.source_audit_unchanged===true);
  let ap=J("core-api"),st=J("core-status");for(const x of B.documentary_delta){const target=x.path[0]==="API_BINDINGS.json"?ap:st;ck("binding-before:"+x.path.join("/"),eq(target[x.path[1]],x.before));target[x.path[1]]=x.after;}
  ck("exact-api-binding-delta",eq(ap,P));ck("exact-status-binding-delta",eq(st,T));
  ck("source-only-status",P.native_acceptance===false&&P.source_genuine_review_pending===true&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.kernel_verified===false&&T.lean_compiler_invoked===false);
  ck("all-restricted-operations-zero",Object.values(I.operations).every(v=>v===0));
  return {schema:"p196-full-frontier-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,reference_count:I.references.length,reference_bytes:I.references.reduce((n,r)=>n+r.pin.bytes,0),checks,qualification:"Source/API/provenance author checks only. No Lean proof, scalar enumeration, old suite, or transcript parser executed."};
}
