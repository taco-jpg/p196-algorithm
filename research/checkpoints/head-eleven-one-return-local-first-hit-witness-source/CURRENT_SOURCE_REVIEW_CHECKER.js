function reviewDifferentSeedWitness(x,H,readerCode){
 const R=new Function(readerCode+";return{makeTypeReader,incomingSyntax,normalizeDefinitionalNot};")(),T=R.makeTypeReader(),ti=JSON.parse(x.types),data=JSON.parse(x.data),checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},fp=s=>H.fingerprint(s),eq=(a,b)=>H.canon(a)===H.canon(b),ns="P196.Research.HeadElevenOneReturnLocalFirstHitWitness.",prep=s=>R.incomingSyntax(s.split(ns).join(""));
 C("whole source frozen",eq(fp(x.source),ti.source));C("whole literal frozen",eq(fp(x.audit),ti.audit));C("whole selected witness data frozen",eq(fp(x.data),ti.data));C("whole original Foundation bound",eq(fp(x.foundation),ti.foundation));
 const defs={};for(const[n,d]of Object.entries(ti.definitions)){C(n+" original defining text exact",eq(fp(x.foundation),d.pin)&&x.foundation.includes(d.raw));defs[n]=T.defFrom(prep(d.raw),n);}
 const name="local_first_hit_with_one_eleven_return",s=T.declaration(prep(x.source),name),a=T.declaration(prep(x.audit),name+"_literal"),norm=z=>R.normalizeDefinitionalNot(T.normalizer(defs)(z));
 C("complete zero-input literal type",s.groups.length===0&&a.groups.length===0&&eq(norm(s.resultAst),norm(a.resultAst)));
 const ss=T.strip(x.source),aa=T.strip(x.audit);
 C("sole accepted original Foundation import",eq([...ss.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 C("literal exact target import",eq([...aa.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["HeadElevenOneReturnLocalFirstHitWitnessCore"]));
 for(const[role,txt]of[["source",ss],["audit",aa]]){
  C(role+" no holes custom axioms unsafe or native decision",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(txt));
  C(role+" one public theorem",[...txt.matchAll(/^theorem (\w+)/gm)].length===1);
  C(role+" both exact original namespace queries",eq([...txt.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>m[1]+" "+m[2]),["check "+(role==="source"?ns+name:"P196.Research.HeadElevenOneReturnLocalFirstHitWitnessLiteralAudit."+name+"_literal"),"print axioms "+(role==="source"?ns+name:"P196.Research.HeadElevenOneReturnLocalFirstHitWitnessLiteralAudit."+name+"_literal")]));
 }
 const computed=ti.computational_definitions_retained;
 for(const d of computed){const name=typeof d==="string"?d:d.name;C(name+" complete computational definition retained",!!T.declaration(prep(x.source),name));}
 const orbit=T.declaration(ss,"recorded_orbits").body;
 C("complete finite history via original step and induction",orbit.includes("induction t with")&&orbit.includes("change step (orbit 9853005 t)=")&&orbit.includes("exact recorded_steps ⟨t,by omega⟩"));
 C("nine original step equalities kernel decidable",T.declaration(ss,"recorded_steps").result.includes("∀ t : Fin 9")&&T.declaration(ss,"recorded_steps").result.includes("step (RecordedValues.getD t.val 0)")&&T.declaration(ss,"recorded_steps").body==="by\n  decide");
 C("canonicality uses complete digit bounds and original value",ss.includes("∀ i : Fin (RecordedWidth t.val), RecordedDigits t.val i.val≤9")&&ss.includes("exact number.trans (recorded_orbits t ht).symm"));
 C("all nine physical maps use full exact output widths",ss.includes("∀ i : Fin (RecordedWidth (t.val+1))")&&ss.includes("exact (recorded_column_steps t).2 ⟨i,hi⟩"));
 C("no earlier palindrome includes starting row",ss.includes("∀ t : Fin 9, ¬ Palindrome")&&ss.includes("Palindrome (orbit 9853005 9)"));
 C("same incoming row final-small and separate first-high witnesses",ss.includes("RecordedColumns 5 1=9")&&ss.includes("RecordedColumns 5 2=2")&&ss.includes("RecordedColumns 6 2=12")&&ss.includes("RecordedColumns 7 3=12")&&ss.includes("∀ i, i<RecordedWidth 8 → RecordedColumns 8 i≤9"));
 C("all literal proof uses exact target theorem",a.body==="by\n  exact "+ns+name||a.body==="by\n  exact "+name);
 C("different seed explicit and no actual196 substitution",data.seed==="9853005"&&data.rows.length===10&&!/\borbit\s+196\b/.test(ss));
 return{schema:"p196-root-different-seed-one-return-witness-source-review-v1",status:"PASS_GENUINE_CURRENT_SOURCE_FULL_LITERAL_NATIVE_PENDING",checks,current_comparisons:checks.length,source:fp(x.source),full_literal_audit:fp(x.audit),interfaces:[{name,inputs:0,whole_type_sha256:fp(JSON.stringify(norm(s.resultAst))).sha256}],recomputed_old_orbits:false,repeated_author_scalar_checks:false,native_execution:0,provider_execution:0,scope:"Complete finite witness for seed9853005 only; no actual196 or t>=110 conclusion."};
}