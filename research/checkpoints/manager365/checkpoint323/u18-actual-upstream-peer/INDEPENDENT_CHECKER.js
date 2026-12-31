"use strict";
function reviewU18(I,H,S,P,F) {
  const C=JSON.parse(I.complete),R=JSON.parse(I.receipt),A=JSON.parse(I.api),V=JSON.parse(I.inverse);
  const Q=JSON.parse(I.supply),M=JSON.parse(I.argument),O=JSON.parse(I.history);
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>P.mask(String(s)).replace(/\s+/g," ").trim();
  const ident=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const ck=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
  const count=(s,t)=>s.split(t).length-1;
  const ds=S.scan(I.source).map(d=>{
    const n=d.declaration.search(/^#print /m);
    return n<0?d:{...d,declaration:d.declaration.slice(0,n).trimEnd(),body:d.body.split(/^#print /m)[0].trimEnd()};
  });
  const pubs=ds.filter(d=>!d.private),privs=ds.filter(d=>d.private);
  const audits={public:P.blocks(I.public),imported:P.blocks(I.imported),full:P.blocks(I.full)};
  const member=new Map(C.members.map(m=>[m.path,m]));
  ck("author.complete.identity",same(H.ident(I.complete),ident(R.complete)));
  ck("author.complete.pin",H.ident(I.complete).git_blob==="151d8e52039e64740748dfec1446c57963c6b3fd");
  ck("author.receipt.pin",H.ident(I.receipt).git_blob==="beac73a9d18116b2841565a12bcea43931493c0c");
  ck("author.member.count",C.members.length===15&&R.members.length===15);
  for(const m of C.members){
    ck("member.hash."+m.path,same(H.ident(m.body),ident(m.identity)));
    const r=R.members.find(x=>x.path===m.path);
    ck("member.receipt."+m.path,!!r&&r.pass&&same(ident(r.identity),H.ident(m.body)));
    ck("member.lookup."+m.path,I.blobs[m.identity.git_blob]===m.body);
  }
  ck("selected.source",same(H.ident(I.source),ident(A.source))&&same(A.source,C.selected.source));
  for(const k of ["public","imported","full"]){
    ck("selected.audit."+k,same(H.ident(I[k]),ident(A.audits[k]))&&same(A.audits[k],C.selected.audits[k]));
  }
  ck("selected.api",same(H.ident(I.api),ident(C.selected.api)));
  ck("selected.inverse",same(H.ident(I.inverse),ident(C.selected.inverse)));
  const imports=[...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("source.imports.literal",same(imports,["P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts"]));
  ck("source.import.binding",A.imports.length===1&&A.imports[0].source.git_blob==="ea92e468931fd9d7908256835b60e8335e41ea65");
  ck("source.options.autoImplicit",/^set_option autoImplicit false$/m.test(I.source));
  ck("source.options.async",/^set_option Elab.async false$/m.test(I.source));
  ck("source.no.proof.escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(P.mask(I.source)));
  ck("source.declaration.count",ds.length===13&&pubs.length===2&&privs.length===11);
  for(const d of ds){
    const a=[...A.public,...A.private].find(x=>x.name===d.name);
    ck("own.entry."+d.name,!!a);
    if(!a)continue;
    for(const k of ["name","qualified","namespace","private","kind","header","binders","type","body","declaration","arity","offset"])
      ck("own."+d.name+"."+k,same(d[k],a[k]));
    ck("own."+d.name+".arguments",same(d.args,a.args));
    ck("own."+d.name+".source",same(ident(a.source_identity),H.ident(I.source)));
  }
  ck("public.order",same(pubs.map(d=>d.name),["EightEighteenUpstreamData","eight_eighteen_upstream"]));
  ck("public.arities",same(pubs.map(d=>d.arity),[7,16]));
  const expectedArgs=["L","W","P","a","r","u","v","q","h","p","g","b","system","joined","incoming","eighteen"];
  ck("public.endpoint.arguments",same(pubs[1].args,expectedArgs));
  ck("public.endpoint.binders",norm(pubs[1].binders)===norm("(L W P : Nat) (a r u v q h p g b : Nat → Nat) (system : EightEntrySystem L W P a r u v q h p g) (joined : GrowingTenJoin L 0 a r u) (incoming : EightAcceptedIncoming L a b) (eighteen : u 5 = 18)"));
  const retained=["EightEntrySystem L W P a r u v q h p g","GrowingTenJoin L 0 a r u","EightAcceptedIncoming L a b","EightFirstExitData W P u v q h p g","EightEighteenUpstreamData L W a r u v q"];
  ck("public.endpoint.complete.conclusion",norm(pubs[1].type)===norm(retained.join(" ∧ ")));
  ck("public.supply.binders",norm(Q.binders)===norm(pubs[1].binders)&&same(Q.args,pubs[1].args));
  ck("public.supply.same.source",same(Q.source,H.ident(I.source)));
  const expectedFields=[
    "u 5 = 18","q 5 = 16","a 5 = 18","r 5 = 9",
    "carry r (W - 6) = 0","carry a 6 = 1","carry a (L - 5) = 1",
    "((a 6 = 0 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0 ∧ r 6 = 9) ∨ (a 6 = 9 ∧ carry a 7 = 1 ∧ r 6 = 8 + carry a (L - 6) ∧ carry a (L - 6) = carry a (L - 7)))",
    "8 ≤ r 6","r 6 ≤ 9","carry r 7 = 0",
    "carry u 6 = 1","carry u (W - 6) = 1","v 5 = 17","carry v 6 = 1","carry v (W - 6) = 1",
    "16 ≤ u 6","u 6 ≤ 18","13 ≤ v 6","v 6 ≤ 18","carry u 7 = 1","carry v 7 = 1",
    "u 6 = 2 * r 6 + carry r (W - 7)",
    "v 6 + 20 = 2 * u 6 + 1 + carry u (W - 7)",
    "q 6 + 20 = 2 * v 6 + 1 + carry v (W - 7)",
    "7 ≤ q 6","q 6 ≤ 18","q 6 ≠ 9","carry q 6 = 1","carry q 7 = q 6 / 10"
  ];
  const fields=F(pubs[0].body).map(f=>f.field);
  ck("public.fields.count",fields.length===30&&A.data_fields.length===30);
  expectedFields.forEach((f,i)=>{
    ck("public.field."+String(i+1).padStart(2,"0"),norm(fields[i])===norm(f));
    ck("api.field."+String(i+1).padStart(2,"0"),norm(A.data_fields[i]?.text)===norm(f));
  });
  const expectedInv={public:[2,23,1],imported:[28,164,19],full:[30,187,20]};
  for(const k of ["public","imported","full"]){
    const bs=audits[k],inv=expectedInv[k],nBody=bs.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="rfl"||b.proof==="exact ⟨rfl, fun _ => rfl⟩").length;
    ck("audit."+k+".count",bs.length===inv[0]);
    ck("audit."+k+".arguments",bs.reduce((a,b)=>a+b.args.length,0)===inv[1]);
    ck("audit."+k+".bodies",nBody===inv[2]);
    ck("audit."+k+".query.count",[...I[k].matchAll(/^#print axioms /gm)].length===inv[0]);
    ck("audit."+k+".declared.carry.owner",!/\bFoldedDecimal\.carry\b/.test(I[k]));
    ck("audit."+k+".inventory",same(A.inventories[k],{assertions:inv[0],binders:inv[1],body_assertions:inv[2],axiom_queries:inv[0]}));
  }
  const checkAudit=(label,d,b)=>{
    ck(label+".query",b.query===d.qualified);
    ck(label+".arguments",same(b.args,d.args));
    ck(label+".binders",norm(b.binders)===norm(d.binders));
    const call=d.qualified+(d.args.length?" "+d.args.join(" "):"");
    const type=d.kind==="def"?call+(d.type==="Prop"?" ↔\n    (":" =\n    (")+d.body+")":d.type;
    ck(label+".full.type",norm(b.type)===norm(type));
    const expectedProof=d.kind==="def"?(d.type==="Prop"?"exact Iff.rfl":"rfl"):"exact "+call;
    ck(label+".proof.application",norm(b.proof)===norm(expectedProof));
    ck(label+".owner.namespace.open",b.opens.includes(d.namespace));
  };
  pubs.forEach((d,i)=>checkAudit("audit.public."+d.name,d,audits.public[i]));
  const importedQualified=A.imported.map(d=>d.qualified);
  ck("imports.contract.count",A.imported.length===25);
  for(let i=0;i<A.imported.length;i++){
    const d=A.imported[i],src=I.blobs[d.owner];
    ck("owner."+d.qualified+".whole.hash",typeof src==="string"&&same(H.ident(src),ident(d.source_identity)));
    ck("owner."+d.qualified+".exact.span",typeof src==="string"&&src.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
    const sd=S.scan("namespace "+d.namespace+"\n"+d.declaration+"\nend "+d.namespace+"\n")[0];
    for(const k of ["header","binders","type","body"])
      ck("owner."+d.qualified+"."+k,norm(sd[k])===norm(d[k]));
    ck("owner."+d.qualified+".arguments",same(sd.args,d.args)&&sd.arity===d.arity);
    checkAudit("audit.imported."+d.name,d,audits.imported[i]);
  }
  for(let i=0;i<audits.full.length;i++){
    const src=i<2?audits.public[i]:audits.imported[i-2],b=audits.full[i];
    ck("audit.full.join."+i+".query",b.query===src.query);
    ck("audit.full.join."+i+".body",b.block===src.block);
    ck("audit.full.join."+i+".arguments",same(b.args,src.args));
  }
  const join=A.growing_join,jb=audits.imported[25],jraw=I.blobs[join.carrier.git_blob];
  ck("join.inherited.whole.identity",same(H.ident(jraw),ident(join.carrier)));
  ck("join.inherited.full.example",jraw.includes(join.complete_example));
  ck("join.audit.full.example",jb.block===join.complete_example);
  ck("join.query",jb.query===join.qualified);
  ck("join.arguments",same(jb.args,["L","b","a","r","u"]));
  ck("join.source.custody.gap.explicit",join.standalone_defining_source_pin==="NOT_HELD_NOT_INVENTED"&&join.new_provider_recovery===false);
  const ca=A.carry,cd=ca.declaration,cs=I.blobs[cd.owner];
  ck("carry.owner.whole",same(H.ident(cs),ident(ca.source_identity)));
  ck("carry.owner.span",cs.slice(cd.offset,cd.offset+cd.declaration.length)===cd.declaration);
  ck("carry.owner.literal",cd.declaration==="def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
  const c1=audits.imported[26],c2=audits.imported[27];
  ck("carry.application.query",c1.query==="DecimalDigits.carry");
  ck("carry.application.binders",norm(c1.binders)==="(q : Nat → Nat) (i : Nat)");
  ck("carry.application.type",c1.type==="Nat");
  ck("carry.application.exact",c1.proof==="exact DecimalDigits.carry q i");
  ck("carry.recursion.query",c2.query==="DecimalDigits.carry");
  ck("carry.recursion.binders",norm(c2.binders)==="(q : Nat → Nat)");
  ck("carry.recursion.complete",norm(c2.type)===norm("DecimalDigits.carry q 0 = 0 ∧ ∀ i, DecimalDigits.carry q (i + 1) = (q i + DecimalDigits.carry q i) / 10"));
  ck("carry.recursion.proof",c2.proof==="exact ⟨rfl, fun _ => rfl⟩");
  ck("inverse.file.count",V.files.length===4);
  for(const f of V.files){
    const m=member.get(f.path);
    ck("inverse."+f.path+".newfile",f.operation==="add_complete_file"&&f.before==="");
    ck("inverse."+f.path+".preimage",same(H.ident(f.before),ident(f.before_identity)));
    ck("inverse."+f.path+".forward",!!m&&f.after===m.body&&same(H.ident(f.after),ident(f.after_identity)));
    ck("inverse."+f.path+".reverse",f.after.slice(0,0)===f.before);
  }
  ck("helpers.count",A.copied_helpers.length===6&&V.copied_helpers.length===6);
  for(const d of A.copied_helpers){
    const donor=I.blobs[d.donor.git_blob],selected=ds.find(x=>x.name===d.name);
    ck("helper."+d.name+".donor.identity",same(H.ident(donor),ident(d.donor)));
    ck("helper."+d.name+".donor.literal",donor.includes(d.declaration));
    ck("helper."+d.name+".selected.literal",selected.declaration===d.selected_declaration&&d.declaration===d.selected_declaration);
  }
  for(const x of V.unchanged_existing_sources)
    ck("parent.unchanged."+x.git_blob,same(H.ident(I.blobs[x.git_blob]),ident(x)));
  const body=pubs[1].body;
  ck("reuse.first_exit.once",count(body,"eight_entry_first_exit_data ")===1);
  ck("reuse.high_fifth.once",count(body,"eight_entry_accepted_high_fifth ")===1);
  ck("retention.constructor",body.includes("refine ⟨retainedSystem, retainedJoin, retainedIncoming, first, ?_⟩"));
  ck("scope.no.new.existential",!/[∃]/.test(pubs[1].type));
  ck("scope.no.actual.wrapper",!/\b(?:Canonical|orbit|FirstGReturn|PostReturn|returnIndex)\b/.test(pubs[1].header));
  ck("scope.inherited.guard.complete",A.imported.find(d=>d.name==="SameCoupledContext").body.includes("SourceGuard g P"));
  ck("scope.inherited.center.complete",A.imported.find(d=>d.name==="Admissible").body.includes("% 2 = 0"));
  ck("scope.room.original",A.imported.find(d=>d.name==="EightEntrySystem").body.startsWith("8 < L ∧ W = L + 1"));
  ck("scope.q.admissible.from.context",body.includes("have aq := ctx.2.1"));
  ck("growing.sixth.true.outer",body.includes("change GCell (a 6) (a 5) (r 6) (carry a 6) (carry a (L - 5))"));
  ck("growing.seventh.true.outer",body.includes("change GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))"));
  ck("contradiction.same.v7",body.includes("have vback7 := actual_back W v 7 av (by omega)")&&body.includes("rw [vSix.2] at vback7"));
  ck("ground.carry.rewrite.guarded",body.includes("rw [q516, ql5] <;> decide"));
  ck("result.only.carry.q7",fields[29]==="carry q 7 = q 6 / 10");
  ck("argument.same.source",same(M.source,H.ident(I.source)));
  ck("author.history.retained",O.events.length===4&&O.no_compiler_event===true);
  ck("author.reproduction.record.exact",I.authorReproduction===I.blobs["be2b5dbeadb729be9a04dad8185fe5e37dac1d86"]);
  const ar=JSON.parse(I.authorReproduction);
  ck("author.reproduction.all642",ar.total===642&&ar.passed===642&&ar.failed===0&&ar.whole_result_equal===true);
  ck("native.zero",A.execution.native===0&&R.execution.native===0&&A.execution.provider===0&&A.execution.enumeration===0&&A.execution.ref===0);
  return {schema:"p196.295.u18-upstream.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"REVIEW_CHECKS_REQUIRE_RESOLUTION",
    selected:{source:H.ident(I.source),public:H.ident(I.public),imported:H.ident(I.imported),full:H.ident(I.full),api:H.ident(I.api),inverse:H.ident(I.inverse)},
    totals:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},
    inventories:expectedInv,declared_port_fields:30,checks,
    execution:{cloud_JS_text_and_hash:true,Lean_parser:0,native:0,host:0,provider:0,enumeration:0,ref:0}};
}
return {reviewU18};
