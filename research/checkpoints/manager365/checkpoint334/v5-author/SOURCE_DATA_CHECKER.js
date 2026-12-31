"use strict";
return function check(I,M){
 const H=Function(I.hash)(),S=Function(I.scanner)(),P=Function(I.auditParser)();
 const C=[],test=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 for(const[k,id]of Object.entries(M.records))test("identity."+k,eq(H.ident(I[k]),id));
 const A=JSON.parse(I.api),V=JSON.parse(I.inverse),D=S.scan(I.source);
 const own=D.filter(d=>!d.private),pa=P.blocks(I.publicAudit),fa=P.blocks(I.fullAudit),old=P.blocks(I.parentFull);
 for(const[k,key]of [["source","source"],["public_audit","publicAudit"],["full_audit","fullAudit"]])test("API.identity."+k,eq(A[k],H.ident(I[key])));
 test("API.declaration.count",D.length===21&&A.declarations.length===21);
 for(let i=0;i<D.length;i++){
  const d=D[i],a=A.declarations[i];
  for(const k of["name","qualified","kind","private","header","binders","args","arity","type","body","declaration"])test("API."+d.name+"."+k,eq(d[k],a[k]));
  test("API."+d.name+".offset",d.offset===a.offset_utf16);
  test("API."+d.name+".hash",eq(H.ident(d.declaration),a.declaration_identity));
 }
 test("public.count",pa.length===7);test("public.arguments",pa.reduce((s,b)=>s+b.args.length,0)===108);
 test("public.bodies",pa.filter(b=>/\brfl\b/.test(b.proof)).length===4);
 test("full.count",fa.length===320);test("full.arguments",fa.reduce((s,b)=>s+b.args.length,0)===2749);
 test("full.bodies",fa.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length===179);
 for(let i=0;i<own.length;i++){
  const d=own[i],b=pa[i],f=fa[old.length+i];
  test("public."+d.name+".query",b.query===d.qualified);
  test("public."+d.name+".binders",norm(b.binders)===norm(d.binders));
  test("public."+d.name+".args",eq(b.args,d.args));
  const ty=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  test("public."+d.name+".type",norm(b.type)===norm(ty));
  test("public."+d.name+".proof",norm(b.proof)===norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  test("public."+d.name+".namespace",b.opens.includes(d.namespace));
  test("full."+d.name+".block",f.block===b.block);test("full."+d.name+".query",f.query===b.query);
  test("full."+d.name+".namespace",f.opens.includes(d.namespace));
  test("source."+d.name+".query",I.source.includes("#print axioms "+d.name+"\n"));
 }
 for(let i=0;i<old.length;i++)for(const k of["query","binders","args","type","proof","block"])test("inherited."+i+"."+k,eq(old[i][k],fa[i][k]));
 test("direct.import",eq([...I.source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation"]));
 for(const[k,body]of [["source",I.parentSource],["public",I.parentPublic],["full",I.parentFull],["api",I.parentAPI]])test("parent."+k,eq(A.direct_import[k],H.ident(body)));
 test("parent.complete",A.direct_import.complete===H.ident(I.parentComplete).git_blob);
 test("owner.namespace",I.parentSource.includes("namespace Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation"));
 test("imports.before.examples",![I.publicAudit,I.fullAudit].some(s=>/^import /m.test(s.slice(s.indexOf("example ")))));
 test("carry.owner",!I.fullAudit.includes("FoldedDecimal.carry"));
 test("no.unavailable.tactics",!/\bby_contra\b|\bNat\.find\b/.test(P.mask(I.source)));
 test("no.axiom_or_execution",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.source)));
 test("no.fresh_witness",!/\b(previous_columns|canonical_exists|Classical\.choose)\b/.test(P.mask(I.source)));
 test("options",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 test("donor.count",A.donor_spans.length===10);
 for(const s of A.donor_spans){
  const text=s.source.git_blob===H.ident(I.parentSource).git_blob?I.parentSource:I.uniformSource,d=D.find(d=>d.name===s.name);
  test("donor."+s.name+".owner",eq(H.ident(text),s.source));
  test("donor."+s.name+".source",text.slice(s.source_offset_utf16,s.source_offset_utf16+s.declaration.length)===s.declaration);
  test("donor."+s.name+".target",I.source.slice(s.target_offset_utf16,s.target_offset_utf16+s.declaration.length)===s.declaration);
  test("donor."+s.name+".literal",d.declaration===s.declaration);
  test("donor."+s.name+".hash",eq(H.ident(s.declaration),s.identity));
  test("donor."+s.name+".private",d.private);
 }
 test("inverse.source",V.source_creation.before===""&&V.source_creation.after===I.source);
 test("inverse.public",V.public_creation.before===""&&V.public_creation.after===I.publicAudit);
 const tail=V.full_assembly.separator+V.full_assembly.appended_public_without_import;
 test("inverse.full.forward",V.full_assembly.import_prefix+I.parentFull+tail===I.fullAudit);
 test("inverse.full.reverse",I.fullAudit.slice(V.full_assembly.import_prefix.length,-tail.length)===I.parentFull);
 test("inverse.helpers",eq(V.copied_helpers,A.donor_spans));
 test("inverse.parent",eq(V.parent_source_unchanged,H.ident(I.parentSource)));
 const get=n=>D.find(d=>d.name===n),has=(n,label,s)=>test(n+"."+label,norm(get(n).declaration).includes(norm(s)));
 for(const[label,s]of[
  ["actual_a","carry u i = a"],["actual_m","carry u (W - i) = m"],["actual_n","carry v (W - i) = n"],
  ["Vordinary0","carry v i = 0"],["V5","v i = 5 + 10 * n"],["U2","u i = 2 + 10 * m + 5 * n"],
  ["Uinner","carry u (W - (i + 1)) = 1 - a"],["Vinner","carry v (W - (i + 1)) = 0"],
  ["flat","FlatNineAt P h p g i"],["growing","GrowingCoupledNineAt W P q h p g i"]
 ])has("OneTenPhaseAt",label,s);
 for(const[label,s]of[
  ["toggle","carry u (i + 1) = 1 - a ∧ carry v (i + 1) = 0"],
  ["eightM","carry u (W - (i + 1)) = (m + n) % 2"],
  ["eightN","carry v (W - (i + 1)) = n"],
  ["seventeenM","carry u (W - (i + 1)) = m"],
  ["seventeenN","carry v (W - (i + 1)) + n = 1"]
 ])has("OneTenMiddleAt",label,s);
 has("OneTenReturnAt","eight","OneTenPhaseAt W P q h p g u v i (1 - a) ((m + n) % 2) n");
 has("OneTenReturnAt","seventeen","OneTenPhaseAt W P q h p g u v i (1 - a) m (1 - n)");
 test("data.state_first",get("OneTenTwoStepData").body.startsWith("OneTenPhaseAt W P q h p g u v i a m n ∧"));
 for(const[label,s]of[
  ["exit","GrowingCoupledLowExit W P q h p g j"],
  ["before","∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s"],
  ["room","i + 2 ≤ j ∧ j < W"],
  ["terminal","i + 2 = j ∧ GrowingCoupledLowExit W P q h p g (i + 2)"],
  ["conditional","q (i + 2) = 10 →"],
  ["Q1","q (i + 2) = 1"],["Q6","q (i + 2) = 6"],["Q9","q (i + 2) = 9"],
  ["Q15","q (i + 2) = 15"],["Q18","q (i + 2) = 18"]
 ])has("OneTenTwoStepData",label,s);
 const start=get("one_ten_phase_of_initial"),local=get("one_ten_two_step"),app=get("one_departure_local_return");
 test("entry.arity",start.arity===12);test("local.arity",local.arity===25);test("adapter.arity",app.arity===22);
 test("entry.parent_first",start.type.startsWith("OneTenContinuationAt W P q h p g u v i m n ∧"));
 test("adapter.parent_first",app.type.startsWith("OneZeroOrdinaryNextData W P q h p g u v d j m n ∧"));
 test("no.return_premise",!local.binders.includes("q (i + 2) = 10")&&!app.binders.includes("q (d + 4) = 10"));
 test("first.room.order",local.body.indexOf("have firstRoom")<local.body.indexOf("one_middle_from_phase"));
 test("forced.middle.before.second_room",local.body.indexOf("have middleBefore")<local.body.indexOf("have secondRoom"));
 test("second.room.before.maps",local.body.indexOf("have secondRoom")<local.body.indexOf("one_return_from_middle"));
 has("one_middle_from_phase","Umap","rw [uv t tRoom, uIn, uBack] at uc");
 has("one_middle_from_phase","Vmap","rw [vq t tRoom, vIn, vBack] at vc");
 has("one_return_from_middle","Umap","rw [uv t tRoom, ul] at uc");
 has("one_return_from_middle","Vmap","rw [vq t tRoom, vl] at vc");
 has("one_return_from_middle","actual_labels","OneTenPhaseAt W P q h p g u v t (1 - a) (carry u (W - t)) (carry v (W - t))");
 has("one_departure_local_return","actual_initial_labels","(carry u (W - (d + 2))) (carry v (W - (d + 2)))");
 test("no.old_phase_substitution",!/\bten_phase_transport\b|\bphase_uv_middle\b|\bphase_uv_return\b/.test(P.mask(I.source)));
 test("no.variable_trace",!D.some(d=>/Walk|Trace|variable/.test(d.name)));
 return{schema:"P196_Q1_LOCAL_TWO_STEP_SOURCE_CHECKS_V1",status:"SOURCE_ONLY_UNCOMPILED",checks:C,total:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),counts:A.counts,execution_scope:"Pure cloud-JS text/API/inverse checks. No Lean/native/provider/host/ref/branch or scalar/word enumeration."};
};