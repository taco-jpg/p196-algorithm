function check(I){
 const {H,U}=new Function(I.engine+"return{H,U};")(),checks=[];
 function ok(name,p){checks.push({name,pass:!!p});if(!p)throw Error(name);}
 const s=I.source,a=I.audit,sg=U.signature(s,I.endpoint);
 ok("source exact",H.textPin(s).git_blob==="3ae0e9d8004128f38ec5502e3d2bc0e8bda2a91a");
 ok("audit exact",H.textPin(a).git_blob==="9109ef172075c11b418ecd6c11517be70c4800ba");
 ok("Foundation exact",H.textPin(I.foundation.raw).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ok("only Foundation import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ok("full15 exact",sg.names.join(" ")==="u v r L i hu hv hr hi hUNg hVNg hUV hVR hLow hReflected");
 ok("source signature exact",sg.source_type===I.signature);
 ok("full15 audit",a.includes("example "+I.signature+" :=")&&a.includes("    "+sg.names.join(" ")));
 ok("public conclusion",sg.returnType==="10 ≤ u i");
 ok("no stronger hidden room",!sg.source_type.includes("0 < i")&&!sg.source_type.includes("i + 1 < L"));
 ok("only two nongrowth clocks",sg.source_type.includes("hUNg : carry u L = 0")&&sg.source_type.includes("hVNg : carry v L = 0")&&!sg.source_type.includes("carry r L = 0"));
 ok("literal reflected ports",sg.source_type.includes("carry u (L - i) = 1 ∧ carry r (L - i) = 1"));
 ok("same current maps",sg.source_type.includes("nextColumns u L i = v i")&&sg.source_type.includes("nextColumns v L i = r i"));
 ok("exact low1/1",sg.source_type.includes("carry u i = 1 ∧ carry v i = 1"));
 for(const row of ["u","v","r"])ok(row+" exact reflected bit",s.includes("carry_bounded "+row+" L h"+row+".2.2.1 (L - 1 - i) (by omega)"));
 for(const row of ["u","r"])ok(row+" exact reflected recurrence",s.includes("(folded_carry_transition "+row+" L i hi h"+row+".2.2.2.1).2"));
 ok("first physical map",s.includes("folded_emission_no_overflow u L i hi hu.2.2.2.1 hUNg")&&s.includes("rw [hUV, hLow.1] at hUEmit"));
 ok("second physical map",s.includes("folded_emission_no_overflow v L i hi hv.2.2.2.1 hVNg")&&s.includes("rw [hVR, hLow.2] at hVEmit"));
 ok("reflected directions",s.includes("rw [hReflected.1] at hUCarry")&&s.includes("rw [hReflected.2] at hRCarry")&&s.includes("ha hb hc hUCarry.symm hUEmit hVEmit hRCarry.symm"));
 const sc=U.signature(s,"scalar_minimum");ok("scalar13",sc.names.length===13);
 ok("scalar current round trip",sc.source_type.includes("(x + a) / 10 = 1")&&sc.source_type.includes("(z + c) / 10 = 1"));
 ok("scalar emissions exact",sc.source_type.includes("y = (x + 1) % 10 + (x + a) % 10")&&sc.source_type.includes("z = (y + 1) % 10 + (y + b) % 10"));
 ok("small branch digit proof",s.includes("have hx : x = 9")&&s.includes("have haOne : a = 1")&&s.includes("simpa only [hx, haOne] using hy")&&s.includes("simpa only [hyZero, Nat.zero_add, hbMod] using hz"));
 ok("explicit bounded residue",s.includes("Nat.mod_eq_of_lt (by omega)")&&s.includes("have hzBound : z ≤ 2"));
 ok("public proof has no omega solver",!U.decl(s,I.endpoint).split(":= by")[1].replace(/\(by omega\)/g,"").includes("omega"));
 for(const name of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow"]){ok("Foundation interface "+name,!!U.signature(I.foundation.raw,name).source_type);}
 ok("source query",s.includes("#print axioms "+I.endpoint));
 ok("audit query",a.includes("#print axioms "+I.module+"."+I.endpoint));
 ok("no holes/custom axioms",!/(?:^|\s)(?:sorry|admit|axiom)(?:\s|$)/m.test(s));
 return{schema:"root370-reflected-ends-minimum-author-report-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length,failures:0,mathematicalReview:I.mathematicalReview,source:H.textPin(s),audit:H.textPin(a),native:0,oldSuiteReplay:0};
}
