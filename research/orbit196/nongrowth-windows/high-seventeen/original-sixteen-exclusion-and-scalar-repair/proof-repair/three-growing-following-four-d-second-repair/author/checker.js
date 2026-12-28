function check(I) {
 const {H,U}=new Function(I.engine+"return{H,U};")(),checks=[];
 function ok(name,condition,detail){checks.push({name,pass:!!condition,detail});if(!condition)throw Error(name);}
 const old=I.oldSource,neo=I.newSource,d=I.delta;
 ok("R1 source exact",H.textPin(old).git_blob==="ce3c749fd4a7437fd2749088df150e8d4283143d");
 ok("R2 source exact",H.textPin(neo).git_blob==="aecf35e1faef50b6038f0e0e794a2e968c075333");
 ok("audit unchanged",I.oldAudit===I.newAudit&&H.textPin(I.newAudit).git_blob==="cd04b9360d829ae91e15d20837f3fd5fe08ac53f");
 ok("exact two failures retained",I.failure.includes(":54:2: error: omega")&&I.failure.includes(":66:2: error: omega")&&I.failure.includes("sorryAx"));
 ok("exact two replacements",d.replacements.length===2&&d.replacements.map(x=>x.name).join(",")==="repair_first_ae,repair_second_ae");
 let inverse=neo;
 for(const r of [...d.replacements].reverse()){
  ok(r.name+" selected body exact",inverse.slice(r.start,r.start+r.after.length)===r.after);
  ok(r.name+" only original omega body",r.before.trim()==="omega");
  inverse=inverse.slice(0,r.start)+r.before+inverse.slice(r.start+r.after.length);
 }
 ok("entire source inverse",inverse===old);
 const pub="three_growing_following_four_D_profiles";
 ok("whole public proof and type unchanged",U.decl(old,pub)===U.decl(neo,pub));
 ok("same fifteen callers",U.signature(neo,pub).names.length===15);
 for(const name of ["back_bit","growing_balance","column_constraints","repair_first_f_balance","repair_second_f_balance","repair_first_f_rows","repair_second_f_rows"]){
  ok(name+" exact reuse",U.decl(old,name)===U.decl(neo,name));
 }
 for(const name of ["repair_first_ae","repair_second_ae"]){
  ok(name+" type unchanged",U.signature(old,name).source_type===U.signature(neo,name).source_type);
 }
 const first=d.replacements[0].after,second=d.replacements[1].after;
 ok("first ordered facts",first.indexOf("8 ≤ E")<first.indexOf("en = 1")&&first.indexOf("en = 1")<first.indexOf("eb = 1")&&first.indexOf("eb = 1")<first.indexOf("E = D + 7")&&first.indexOf("E = D + 7")<first.indexOf("an = ab"));
 ok("second ordered facts",second.indexOf("9 ≤ E")<second.indexOf("en = 1")&&second.indexOf("en = 1")<second.indexOf("eb = 1")&&second.indexOf("eb = 1")<second.indexOf("E = D + 7")&&second.indexOf("E = D + 7")<second.indexOf("an = 0"));
 ok("first bit split explicit",first.includes("by_cases hAnZero : an = 0 <;> omega"));
 ok("exact conclusion assemblies",first.includes("⟨hEn, hEb, hEValue, hAnEq, by omega⟩")&&second.includes("⟨hAnZero, hEn, hEb, hEValue, by omega⟩"));
 ok("no holes or custom axioms",!/(?:^|\s)(?:sorry|admit|axiom)(?:\s|$)/m.test(neo));
 ok("one source build",I.build.builds===1&&I.build.failedBuilds===0);
 ok("no old comparison or native rerun",I.reuse.oldComparisonsReexecuted===0&&I.reuse.oldClassifierReexecuted===0&&I.reuse.nativeByRoot===0);
 return {schema:"root370-full15-r2-focused-author-report-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length,failures:0,mathematicalReview:I.mathematicalReview,scope:"Two actually failed private arithmetic proof bodies only; all public/other private bytes retained.",source:H.textPin(neo),audit:H.textPin(I.newAudit),native:0};
}
