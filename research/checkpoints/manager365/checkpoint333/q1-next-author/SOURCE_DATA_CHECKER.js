"use strict";
return function check(I, manifest) {
  const H=Function(I.hash)(),S=Function(I.scanner)(),P=Function(I.auditParser)();
  const records=[];
  const check=(name,ok,observed)=>records.push({name,pass:!!ok,...(observed===undefined?{}:{observed})});
  const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const [key,id] of Object.entries(manifest.records)) check("identity."+key,same(H.ident(I[key]),id));
  const A=JSON.parse(I.api),V=JSON.parse(I.inverse);
  const D=S.scan(I.source),parent=S.scan(I.parentSource),uniform=S.scan(I.uniformSource);
  const published=D.filter(d=>!d.private),pb=P.blocks(I.publicAudit),fb=P.blocks(I.fullAudit),oldfb=P.blocks(I.parentFull);
  check("source.api.identity",same(A.source,H.ident(I.source)));
  check("public.api.identity",same(A.public_audit,H.ident(I.publicAudit)));
  check("full.api.identity",same(A.full_audit,H.ident(I.fullAudit)));
  check("public.count",pb.length===7);
  check("public.arguments",pb.reduce((s,d)=>s+d.args.length,0)===87);
  check("public.bodies",pb.filter(b=>/Iff\.rfl/.test(b.proof)).length===5);
  check("full.count",fb.length===313);
  check("full.arguments",fb.reduce((s,d)=>s+d.args.length,0)===2641);
  check("full.bodies",fb.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length===175);
  check("api.counts",same(A.counts,{public:{declarations:7,arguments:87,body_assertions:5},full:{declarations:313,arguments:2641,body_assertions:175}}));
  check("declaration.count",D.length===19&&A.declarations.length===19);
  for(let i=0;i<D.length;i++){
    const d=D[i],a=A.declarations[i];
    for(const key of ["name","qualified","kind","private","header","binders","args","arity","type","body","declaration"])
      check("api."+d.name+"."+key,same(d[key],a[key]));
    check("api."+d.name+".offset",d.offset===a.offset_utf16);
    check("api."+d.name+".identity",same(H.ident(d.declaration),a.declaration_identity));
  }
  for(let i=0;i<published.length;i++){
    const d=published[i],b=pb[i],f=fb[oldfb.length+i];
    check("public."+d.name+".query",b.query===d.qualified);
    check("public."+d.name+".binders",norm(b.binders)===norm(d.binders));
    check("public."+d.name+".arguments",same(b.args,d.args));
    const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
    check("public."+d.name+".type",norm(b.type)===norm(expected));
    check("public."+d.name+".proof",norm(b.proof)===norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
    check("public."+d.name+".namespace",b.opens.includes(d.namespace));
    check("full."+d.name+".query",f.query===b.query);
    check("full."+d.name+".block",f.block===b.block);
    check("full."+d.name+".namespace",f.opens.includes(d.namespace));
    check("source."+d.name+".axiom_query",I.source.includes("#print axioms "+d.name+"\n"));
  }
  for(let i=0;i<oldfb.length;i++){
    const x=oldfb[i],y=fb[i];
    check("inherited."+i+".query",x.query===y.query);
    check("inherited."+i+".binders",x.binders===y.binders);
    check("inherited."+i+".arguments",same(x.args,y.args));
    check("inherited."+i+".type",x.type===y.type);
    check("inherited."+i+".proof",x.proof===y.proof);
    check("inherited."+i+".block",x.block===y.block);
  }
  const imports=[...I.source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  check("direct.import",same(imports,["P196.Direct196Nongrowth.TwoEntryTenOnePhaseDeparture"]));
  check("direct.owner.namespace",I.parentSource.includes("namespace Direct196Nongrowth.TwoEntryTenOnePhaseDeparture\n"));
  check("parent.source.identity",same(A.parent.source,H.ident(I.parentSource)));
  check("parent.public.identity",same(A.parent.public,H.ident(I.parentPublic)));
  check("parent.full.identity",same(A.parent.full,H.ident(I.parentFull)));
  check("parent.peer.identity",A.parent.peer_complete===H.ident(I.parentPeer).git_blob);
  check("own.public.import",I.publicAudit.startsWith("import "+A.module+"\n"));
  check("own.full.import",I.fullAudit.startsWith("import "+A.module+"\n"));
  check("public.import.order",!/^import /m.test(I.publicAudit.slice(I.publicAudit.indexOf("example "))));
  check("full.import.order",!/^import /m.test(I.fullAudit.slice(I.fullAudit.indexOf("example "))));
  check("full.declared.carry.owner",!I.fullAudit.includes("FoldedDecimal.carry"));
  check("option.autoImplicit",I.source.includes("set_option autoImplicit false"));
  check("option.async",I.source.includes("set_option Elab.async false"));
  check("no.new.assumption_or_execution",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.source)));
  check("no.unavailable.tactics",!/\bby_contra\b|\bNat\.find\b/.test(P.mask(I.source)));
  check("no.new.witness.selection",!/\b(Classical\.choose|Nat\.find|canonical_exists|previous_columns)\b/.test(P.mask(I.source)));
  check("copy.count",A.donor_spans.length===8);
  for(const span of A.donor_spans){
    const donor=span.source.git_blob===H.ident(I.parentSource).git_blob?I.parentSource:I.uniformSource;
    const d=D.find(d=>d.name===span.name);
    check("copy."+span.name+".source_identity",same(H.ident(donor),span.source));
    check("copy."+span.name+".source_span",donor.slice(span.source_offset_utf16,span.source_offset_utf16+span.declaration.length)===span.declaration);
    check("copy."+span.name+".target_span",I.source.slice(span.target_offset_utf16,span.target_offset_utf16+span.declaration.length)===span.declaration);
    check("copy."+span.name+".literal",d.declaration===span.declaration);
    check("copy."+span.name+".identity",same(H.ident(span.declaration),span.identity));
    check("copy."+span.name+".private",d.private===true);
  }
  check("inverse.source.forward",V.source_creation.before===""&&V.source_creation.after===I.source);
  check("inverse.source.reverse",V.source_creation.after.slice(V.source_creation.after.length)==="");
  check("inverse.public.forward",V.public_creation.before===""&&V.public_creation.after===I.publicAudit);
  const assembly=V.full_assembly.import_prefix+I.parentFull+V.full_assembly.separator+V.full_assembly.appended_public_without_import;
  check("inverse.full.forward",assembly===I.fullAudit);
  check("inverse.full.reverse",I.fullAudit.slice(V.full_assembly.import_prefix.length,I.fullAudit.length-(V.full_assembly.separator+V.full_assembly.appended_public_without_import).length)===I.parentFull);
  check("inverse.full.identity",same(H.ident(I.fullAudit),V.full_assembly.result));
  check("inverse.parent.identity",same(H.ident(I.parentFull),V.full_assembly.parent_full));
  check("inverse.donors",same(A.donor_spans,V.copied_private_declarations));
  const ng=D.find(d=>d.name==="ten_phase_one_continuation"),pg=parent.find(d=>d.name==="ten_phase_one_departure");
  const nr=D.find(d=>d.name==="seventeen_fifteen_one_continuation"),pr=parent.find(d=>d.name==="seventeen_fifteen_one_transport");
  for(const [label,next,old] of [["generic24",ng,pg],["raw17",nr,pr]]){
    check(label+".binders",next.binders===old.binders);
    check(label+".args",same(next.args,old.args));
    check(label+".whole_parent_first",next.type.startsWith("("+old.type+") ∧"));
    check(label+".one_parent_call",(next.body.match(new RegExp("\\b"+old.name+"\\b","g"))||[]).length===1);
    check(label+".ordered_parent_call",norm(next.body).includes(norm(old.name+" "+old.args.join(" "))));
  }
  const dep=D.find(d=>d.name==="OneZeroOrdinaryNextData");
  check("data.whole_departure_first",dep.body.startsWith("TenOneDepartureData W P q h p g u v d m n ∧"));
  for(const [label,needle] of [
    ["room","d + 2 ≤ j ∧ j < W"],
    ["zero_inlets","carry u (d + 2) = 0 ∧ carry v (d + 2) = 0"],
    ["q9_exception_kept","q (d + 2) ≠ 9 → q (d + 2) ≠ 18"],
    ["terminal","d + 2 = j ∧ GrowingCoupledLowExit W P q h p g (d + 2)"],
    ["strict","d + 2 < j ∧ GrowingCoupledNineAt W P q h p g (d + 2)"],
    ["not_old","∀ m' n', ¬ TenCarryPhaseAt W P q h p g u v (d + 2) m' n'"],
    ["new_mode","OneTenContinuationAt W P q h p g u v (d + 2)"]
  ])check("data."+label,norm(dep.body).includes(norm(needle)));
  const z=D.find(d=>d.name==="ZeroOrdinaryPort").body;
  check("zero.complete_exception",norm(z).includes(norm("x = 9 ∧ y = 9 ∧ back = 1 ∧ out = 0 ∧ inner = 1")));
  check("zero.parity",norm(z).includes(norm("inner = y % 2")));
  check("zero.regular",norm(z).includes(norm("out = back ∧ x = y / 2 + 10 * back")));
  const mode=D.find(d=>d.name==="OneTenContinuationAt").body;
  for(const [label,needle] of [
    ["V5","v i = 5 + 10 * n"],["U2","u i = 2 + 10 * m + 5 * n"],
    ["U_inner1","carry u (W - (i + 1)) = 1"],["V_inner0","carry v (W - (i + 1)) = 0"],
    ["real_m","carry u (W - i) = m"],["real_n","carry v (W - i) = n"]
  ])check("mode."+label,norm(mode).includes(norm(needle)));
  const next=D.find(d=>d.name==="one_next_from_departure").body;
  check("room.before.all.maps",next.indexOf("have tRoom")<next.indexOf("actual_ng_cell W u t"));
  check("true.U.map",norm(next).includes(norm("rw [uv t tRoom, uZeroT] at uc")));
  check("true.V.map",norm(next).includes(norm("rw [vq t tRoom, vZeroT] at vc")));
  check("true.growing.shift",norm(next).includes(norm("rw [qh t (by omega), previous] at qc")));
  check("Q10.strict.before_flat",next.indexOf("have earlier : t < j",next.indexOf("intro ten"))<next.indexOf("have flat : FlatNineAt"));
  check("count.original",norm(D.find(d=>d.name==="one_next_refines_walk").body).includes(norm("supplied count positive bounded walk one")));
  check("raw.same.system",nr.body.includes("have system := old.1.1.1"));
  check("raw.center.room",norm(nr.body).includes(norm("have center := supplied.1.1")));
  check("raw.same.before",nr.body.includes("supplied.1.2.2.1 supplied.2"));
  check("no.fictitious.parent_name",!/\bOneFollowingAt\b/.test(P.mask(I.source)));
  return {
    schema:"P196_SOURCE_DATA_CHECKS_V1",
    status:"SOURCE_ONLY_UNCOMPILED",
    checks:records,total:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass),
    counts:A.counts,
    execution_scope:"Pure JavaScript identity, declaration, audit, inverse and source-text checks only. No Lean/parser process, proof execution, native/provider action, scalar tuple enumeration or occurrence test."
  };
};