function reviewMotifInsertionBody(input,H){
 const checks=[], D={}; const t=(n,p)=>checks.push({name:n,pass:!!p});
 for(const [k,r] of Object.entries(input.documents)){t("bytes."+k,H.equal(H.textPin(r.raw),r.pin));if(!k.endsWith("_source")&&!k.endsWith("_driver"))D[k]=JSON.parse(r.raw);}
 const src=input.documents.insertion_source.raw,drv=input.documents.insertion_driver.raw,A=D.insertion_api,decls=D.insertion_decls.declarations,T=D.insertion_types;
 t("api-source",H.equal(A.subject.source,input.documents.insertion_source.pin)&&A.subject.full_source_utf8===src);
 t("api-driver",H.equal(A.subject.driver,input.documents.insertion_driver.pin)&&A.subject.full_driver_utf8===drv);
 t("all-declarations",decls.length===8&&decls.filter(r=>!r.private).length===7);
 for(const [i,r]of decls.entries()){
  t("declaration-index."+i,r.index===i);
  t("declaration-source."+i,H.equal(r.source,input.documents.insertion_source.pin));
  t("declaration-extent."+i,src.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  t("declaration-header."+i,r.full_declaration.startsWith(r.full_header)&&H.equal(H.textPin(r.full_header),r.header_identity));
  t("declaration-identity."+i,H.equal(H.textPin(r.full_declaration),r.declaration_identity));
  t("declaration-name."+i,r.qualified_name===r.namespace+"."+r.name&&r.namespace==="P196.OriginalMotifInsertion");
 }
 t("types-whole-driver",T.full_driver_utf8===drv);
 t("types-pins",H.equal(T.source,input.documents.insertion_source.pin)&&H.equal(T.driver,input.documents.insertion_driver.pin));
 t("api-types-literal",H.equal(A.public_types,T.types));
 t("public-type-count",T.types.length===7);
 const pubs=decls.filter(r=>!r.private);
 for(const [i,r]of T.types.entries()){
  const d=pubs[i];
  t("type-order."+i,r.index===i&&r.qualified_name===d.qualified_name&&r.source_declaration_name===d.name);
  t("type-source-driver."+i,H.equal(r.source,input.documents.insertion_source.pin)&&H.equal(r.driver,input.documents.insertion_driver.pin));
  t("type-declaration-extent."+i,r.source_start_utf16===d.source_start_utf16&&r.source_end_utf16===d.source_end_utf16&&r.complete_header===d.full_header);
  t("type-example-extent."+i,drv.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_example);
  t("type-example-hash."+i,H.equal(H.textPin(r.full_example),r.example_identity));
  t("type-example-complete."+i,r.full_example==="example : "+r.full_type+" :=\n  "+r.qualified_name);
  t("type-equality."+i,r.full_type===r.complete_type);
 }
 const expected=[
 "List Nat → List Nat → Prop",
 "Word → Word → Prop",
 "Word → List Nat",
 "(Nat → Nat) → Nat → Nat → Word",
 "∀ (f : Frame) (k added : Nat),\n    HalfInsertion (f.word k) (f.word (k + added))",
 "∀ {p : Nat} (C : MotifCertificate p) (i : Fin p)\n    (q : Nat → Nat) (L n period k added : Nat)\n    (hstart : actualHalfWord q L n = (C.frame i).word k)\n    (hreturn : actualHalfWord q L (n + period) =\n      (C.frame i).word (k + added)),\n    HalfInsertion (actualHalfWord q L n)\n      (actualHalfWord q L (n + period))",
 "∀ (u v : Word) (h : HalfInsertion u v),\n    ∃ left inserted right : List Nat,\n      u.pairs = left ++ right ∧\n      fullCoefficients v =\n        left ++ inserted ++ right ++ u.center.toList ++\n          right.reverse ++ inserted.reverse ++ left.reverse"];
 for(let i=0;i<expected.length;i++)t("independent-full-type."+i,T.types[i].full_type===expected[i]);
 const audits=[...drv.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const sa=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>"P196.OriginalMotifInsertion."+m[1]);
 t("ordered-audits",audits.length===3&&H.equal(audits,T.ordered_audits)&&H.equal(audits,A.ordered_axiom_audits)&&H.equal(audits,sa));
 for(const [name,row]of Object.entries({source:D.insertion_addition.source,driver:D.insertion_addition.driver})){
  const raw=name==="source"?src:drv,pin=input.documents["insertion_"+name].pin;
  t("whole-addition."+name,H.equal(row.pin,pin)&&row.before_utf8===""&&row.after_utf8===raw&&row.inverse_utf8==="");
 }
 t("source-import",src.startsWith("import P196.OriginalMotifCertificate\n"));
 t("driver-import",drv.startsWith("import P196.OriginalMotifInsertion\n"));
 t("explicit-lexical-context",src.includes("namespace P196.OriginalMotifInsertion")&&src.includes("open Agent107.FoldedTransducer")&&src.includes("open P196.OriginalMotifCertificate"));
 const donor=D.motif_decls.declarations.find(r=>r.name==="motifPower_add"),local=decls.find(r=>r.name==="power_add");
 t("literal-private-power-adapter",local.full_declaration===donor.full_declaration.replace("motifPower_add","power_add"));
 t("actual-iterated-half-row",decls.find(r=>r.name==="actualHalfWord").full_declaration==="def actualHalfWord (q : Nat → Nat) (L n : Nat) : Word :=\n  foldPrefix (OverflowCarryNormalization.iterPairs q L n).1\n    (OverflowCarryNormalization.iterPairs q L n).2");
 t("true-center-preserved",decls.find(r=>r.name==="HalfInsertion").full_declaration==="def HalfInsertion (u v : Word) : Prop :=\n  u.center = v.center ∧ SingleInsertion u.pairs v.pairs");
 t("full-row-is-reflected",decls.find(r=>r.name==="fullCoefficients").full_declaration==="def fullCoefficients (w : Word) : List Nat :=\n  (w.pairs ++ w.center.toList) ++ w.pairs.reverse");
 return{schema:"P196_MOTIF_INSERTION_BODY_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,scope:"Unchanged insertion source, driver, seven complete public types, and three ordered audits only; parent successor API rebind is pending.",source_invocations:0,native_invocations:0};
}
