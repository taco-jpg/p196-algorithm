function buildPrecenterQExposure(I) {
const {H,U}=new Function(I.utils+"return {H,U};")();
const checks=[]; function ck(name,ok){checks.push({name,passed:!!ok});if(!ok)throw new Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const key of ["source","audit","metadata","packet"])ck("frozen "+key+" pin",eq(H.textPin(I[key]),I.pins[key]));
const name="precenter_six_large_exit_q_prefix";
const oldName="precenter_six_large_exit";
const d=U.decl(I.source,oldName),at=d.indexOf(" := by\n");
ck("original F6 declaration pin",eq(H.textPin(d),I.six_decl_pin));
const r="(iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 6 = 13";
const nr="("+r+") ∧\n"+
"    (iterPairs f L 6).1 = L + 3 ∧\n"+
"    Admissible (L + 3) (iterPairs f L 6).2 ∧\n"+
"    [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1,\n"+
"      (iterPairs f L 6).2 2, (iterPairs f L 6).2 3,\n"+
"      (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11, 2, 7, 16, 17, 15]";
const tail="  refine ⟨?_, ?_⟩\n"+
"  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame\n"+
"  · exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 6) hSame).trans hSValue\n";
const nt="  have hSameQ : iterPairs f L 6 = (L + 3, q) := by\n"+
"    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]\n"+
"  have hQPrefix6 : [q 0, q 1, q 2, q 3, q 4, q 5] = [11, 2, 7, 16, 17, 15] := by\n"+
"    have he := congrArg (fun xs : List Nat => xs.take 6) hQPrefix\n"+
"    exact he\n"+
"  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩\n"+
"  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame\n"+
"  · exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 6) hSame).trans hSValue\n"+
"  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ\n"+
"  · simpa only [hSameQ] using hAdmQ\n"+
"  · simpa only [hSameQ] using hQPrefix6\n";
ck("unique old tail",d.split(tail).length===2);
ck("unique old result",d.slice(0,at).split(r).length===2);
const nd=d.slice(0,at).replace("theorem "+oldName+" ","theorem "+name+" ").replace(r,nr)+" := by\n"+d.slice(at+7).replace(tail,nt);
const end="end P196.Direct196Nongrowth.GroupThreePrecenterFuture\n";
ck("exact namespace suffix",I.source.endsWith(end));
const prefix=I.source.slice(0,-end.length);
const insertion=nd+"\n";
const source=prefix+insertion+end;
ck("whole source inverse",source.slice(0,prefix.length)+end===I.source);
for(const n of [oldName,"precenter_fifteen_high_exit"])ck(n+" declaration unchanged",U.decl(source,n)===U.decl(I.source,n));
const sig=U.signature(source,name),os=U.signature(I.source,oldName);
ck("fourteen names unchanged",eq(sig.names,os.names)&&sig.names.length===14);
ck("fourteen binders unchanged",sig.binderText===os.binderText);
const body=d.slice(at+7),nb=nd.slice(nd.indexOf(" := by\n")+7);
ck("inherited proof prefix byte-identical",body.slice(0,body.indexOf(tail))===nb.slice(0,nb.indexOf(nt)));
ck("new tail has no arithmetic proof",!/\bomega\b|\bdecide\b/.test(nt));
ck("literal take six",nt.includes("xs.take 6) hQPrefix"));
ck("actual sixth iterate",nt.includes("[iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]"));
ck("existing admissibility",nt.includes("using hAdmQ"));
ck("whole old result retained",sig.returnType.startsWith("("+r+") ∧"));
const full_type="∀ "+sig.binderText.trim()+",\n    "+sig.returnType.trim();
const fq="P196.Direct196Nongrowth.GroupThreePrecenterFuture."+name;
const aa="example : "+full_type+" := @"+fq+"\n\n#print axioms "+fq+"\n\n";
const audit=I.audit+aa;
ck("old audit exact prefix",audit.startsWith(I.audit));
ck("audit inverse",audit.slice(0,-aa.length)===I.audit);
ck("three examples",(audit.match(/^example : /gm)||[]).length===3);
ck("three axiom queries",(audit.match(/^#print axioms /gm)||[]).length===3);
ck("correct sole import",(source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("three public theorems",(source.match(/^theorem /gm)||[]).length===3);
ck("no placeholders or native evaluator",!/\bsorry\b|\badmit\b|\bnative_decide\b/.test(source));
const oldMeta=JSON.parse(I.metadata),meta=JSON.parse(I.metadata);
meta.source=H.textPin(source);meta.audit=H.textPin(audit);meta.full_endpoints=3;
const ep={name,fully_qualified_name:fq,arguments:14,argument_names:sig.names,full_type};
meta.endpoints.push(ep);
ck("old endpoint metadata exact",eq(meta.endpoints.slice(0,2),oldMeta.endpoints));
const delta={schema:"p196-precenter-q-exposure-delta-v1",baseline:I.pins,current:{source:H.textPin(source),audit:H.textPin(audit)},source_insertion:{before:end,text:insertion},audit_append:aa,proof:{old_declaration:H.textPin(d),copied_prefix:H.textPin(body.slice(0,body.indexOf(tail))),old_tail:tail,new_tail:nt},old_theorem_bodies_unchanged:true,old_audits_unchanged:true};
const report={schema:"p196-precenter-q-exposure-author-review-v1",passed:checks.every(x=>x.passed),checks,findings:[
"Corrected Foundation import retained.",
"Both original theorem declarations and proof bodies remain byte-identical.",
"Both complete original literal audit examples and queries remain an exact prefix.",
"New endpoint has the exact existing fourteen F5=6 inputs.",
"The complete inherited proof up to its final construction is copied literally.",
"Only SAME sixth iterate, admissibility and take-six Q prefix are exposed.",
"No new arithmetic, downstream cascade, search or transport proof is added.",
"Source and audit have exact removal inverses.",
"Old source producer, graph, census and mathematical review suites were not run.",
"Substantive pre-center peer remains separate; no native claim.",
"Deferred exit-port calculation retains cut>=13 and selected k=3 conditions."
],source:H.textPin(source),audit:H.textPin(audit),full_endpoints:3,arguments:[14,14,14],new_endpoint:ep,prior_import_review:I.prior_import_review,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0}};
return {source,audit,metadata:U.json(meta),delta:U.json(delta),report:U.json(report)};
}
