function verify235Source(files,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sourcePath="source/OneEightLow111ThirteenEightSuccessor.lean";
 const auditPath="source/OneEightLow111ThirteenEightSuccessorAudit.lean";
 const source=files[sourcePath],audit=files[auditPath];
 const U=(0,eval)(files["tools/TYPE_UTILITIES.js"]+"\n({decls,telescope,balanced,compact,leanTypeAST,canonicalTypeAST,eraseScopedLiteralLets})");
 const defs=JSON.parse(files["LITERAL_DEFINITIONS.json"]);
 const S=(0,eval)(files["tools/STRICT_TYPE_UTILITIES.js"]+"\nmakeStrictReview")(U,defs);
 const render=(0,eval)(files["tools/RENDER_LITERAL.js"]+"\nrenderStrictType");
 const generate=(0,eval)(files["tools/GENERATE_LITERAL_AUDIT.js"]+"\ngenerate235Audit");
 const rebuild=(0,eval)(files["tools/REBUILD_SOURCE.js"]+"\nrebuild235Source");
 const ds=U.decls(source),ad=U.decls(audit),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const parent=files["reference/OneEightLow111SmallSurvivorSuccessor.lean"];
 const supplier=files["reference/OneEightLow111SmallSevenLowerFour.lean"];
 const pd=U.decls(parent),sd=U.decls(supplier);
 const names=["same_matched_six_eight_low011_successor","same_small_low110_thirteen_eight_successor"];
 const recipe=JSON.parse(files["DATA_INPUT_RECIPE.json"]);
 for(const row of recipe.inputs) {
   const body=files[row.path];
   add("whole-input:"+row.path,typeof body==="string"&&H.canon(H.fingerprint(body))===H.canon(row.pin),row.pin);
 }
 add("source-final-git",H.fingerprint(source).git_blob_sha1==="2205e38a553c9b973eb4207fe7add833e5f2184f",H.fingerprint(source));
 add("audit-final-git",H.fingerprint(audit).git_blob_sha1==="a2b7b0391832f10986af4bba4b9e3480640ead01",H.fingerprint(audit));
 add("source-import",same([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["OneEightLow111SmallSurvivorSuccessor"]),"sole accepted228");
 add("audit-import",same([...audit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["OneEightLow111ThirteenEightSuccessor"]),"sole new235 source");
 const sourceNS="P196.Research.OneEightLow111ThirteenEightSuccessor";
 for(const [role,text,ns] of [["source",source,sourceNS],["audit",audit,sourceNS+"Audit"]]) {
   add(role+"-namespace",text.includes("\nnamespace "+ns+"\n")&&text.endsWith("\nend "+ns+"\n"),ns);
   add(role+"-delimiters",U.balanced(text),"all (), [], {} balanced");
   add(role+"-autoImplicit",text.includes("set_option autoImplicit false"),"unchanged strict spelling");
   add(role+"-async",text.includes("set_option Elab.async false"),"sequential elaboration");
   add(role+"-no-unproved-placeholder",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(text),"no inserted unproved axiom or native tactic");
 }
 add("source-public-names",same(ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names),names);
 add("audit-literal-names",same(ad.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names.map(n=>"literal_"+n)),"two full literals");
 const sourceQueries=[...source.matchAll(/^#(check|print axioms) ([^\n]+)$/gm)].map(m=>[m[1],m[2]]);
 const auditQueries=[...audit.matchAll(/^#(check|print axioms) ([^\n]+)$/gm)].map(m=>[m[1],m[2]]);
 const expected=names.flatMap(n=>[["check",n],["print axioms",n]]);
 add("source-four-query-order",same(sourceQueries,expected),sourceQueries);
 add("audit-four-query-order",same(auditQueries,expected.map(([k,n])=>[k,"literal_"+n])),auditQueries);
 add("eight-total-queries",sourceQueries.length+auditQueries.length===8,"4+4 required outputs, not measured native output");
 for(const name of names) {
   const d=by[name],literal=ad.find(x=>x.name==="literal_"+name);
   const a=S.binders(d.header),b=S.binders(literal.header);
   add(name+":arity",a.args.length===17&&b.args.length===17,{source:a.args.length,literal:b.args.length});
   add(name+":argument-names",same(a.args,b.args),a.args);
   a.groups.forEach((g,i)=>{
     add(name+":binder-names:"+i,same(g.names,b.groups[i].names)&&g.delimiter===b.groups[i].delimiter,g.names);
     const result=S.compare(g.type,b.groups[i].type);
     add(name+":full-binder-type:"+i,result.pass,{source:g.type,literal:b.groups[i].type});
   });
   const result=S.compare(a.result,b.result);
   add(name+":full-result",result.pass,{expanded_source:result.source_ast,expanded_literal:result.literal_ast});
   add(name+":exact-application",literal.body.trim()==="by\n  exact "+name+" "+a.args.join(" "),"same seventeen arguments in order");
   add(name+":no-public-omega",!(/\bomega\b/.test(d.body)),"public proof uses typed scalar suppliers/equality composition only");
 }
 add("literal-regeneration",generate(source,U,S,render)===audit,"whole audit regenerated from complete named types");
 const attachment=S.binders(by[names[1]].header),old=S.binders(pd.find(d=>d.name==="same_small_low110_surviving_next_support").header);
 add("original17-complete-telescope",same(attachment.groups,old.groups)&&same(attachment.args,old.args),"exact original228 caller binder names/types/order");
 add("whole-parent-result-retained",by[names[1]].header.includes("SmallLow110NextSupport P U W L i ∧")&&by[names[1]].body.includes("refine ⟨previous,?_⟩"),"entire parent returned before implication");
 add("conclusion-only-q13-u8",by[names[1]].header.includes("L i=13 →\n        U (i+1)=8 → SixEightSuccessorSupport P U W L (i+1)"),"guards remain conclusion-side");
 const attachmentBody=by[names[1]].body;
 add("same-selected-parent",attachmentBody.includes("have retained := previous")&&attachmentBody.includes("obtain ⟨base,data,room,rows,_q3,_q4,_q5,_q8,_q12,q13,_q14⟩ := retained"),"no independently chosen predecessor");
 add("same-q13-emission",attachmentBody.includes("obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q13 qThirteen"),"original exact next-base witness");
 add("exact-base-cancellation",attachmentBody.includes("emission.trans (congrArg (fun z : Nat => z+nextBase) baseTwo)")&&attachmentBody.includes("(Nat.add_left_cancel summed).symm"),"no omega over existential parent");
 add("same-generic-inlet",attachmentBody.includes("⟨room,matchedSix,eight,nextULow,nextTLow,nextRLow⟩")&&attachmentBody.includes("P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet"),"SAME P/U/W/L/j and original guards");
 for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])
   add("exact-reused-helper:"+name,by[name].block===sd.find(d=>d.name===name).block,"zero new mathematical credit");
 const delta=JSON.parse(files["history/AUTHOR_PREFREEZE_PROOF_DELTA.json"]);
 add("exact-source-rebuild",rebuild(files)===source,"two explicit author prefreeze proof transformations");
 let back=source;
 for(const g of [...delta.groups].reverse()){add("inverse-unique:"+g.name,back.split(g.after).length===2,g.name);back=back.replace(g.after,g.before);}
 add("whole-source-inverse",back===files["history/INITIAL_SOURCE_PREFREEZE.lean.txt"],"original complete source retained");
 const initialDecls=U.decls(back);
 for(const d of ds) {
   const oldDecl=initialDecls.find(x=>x.name===d.name);
   add("prefreeze-header-exact:"+d.name,oldDecl&&oldDecl.header===d.header,"all22 declaration headers remain exact");
 }
 const generic=by[names[0]].body;
 add("derived-room",generic.includes("room_after_nonhead P W i hP inside hP0 notHead"),"matched6 is not head10");
 add("room-before-phase",generic.indexOf("have room : j<W")<generic.indexOf("have phase :="),"room is established before phase step");
 add("same-phase-supplier",generic.includes("same_matched_ancestor_phase_step P U W i 6\n    hP room hGrowP hPU (by decide) matched"),"same accepted exact phase supplier");
 add("phase-bound-before-arithmetic",generic.indexOf("have nextBounds : 5≤U j ∧ U j≤16")<generic.indexOf("have currentT :"),"large phase context is not passed to omega");
 for(const term of ["have currentHighU : carry U (L-i)=(U i+a)/10","have currentHighT : carry T (L-i)=(T i+b)/10","have currentHighR : carry R (L-i)=(R i+c)/10","have nextHighU : a=(U j+d)/10","have nextHighT : b=(T j+e)/10","have nextHighR : c=(R j+f)/10"])
   add("actual-reflected-equation:"+term,generic.includes(term),"actual index and free bit retained");
 for(const term of ["have currentRows : SmallLow011SelectedRows U L i","have nextRows : SmallLow011SelectedRows U L j","dBit eBit fBit","nextHighU nextHighT nextHighR qValue nextT nextR"])
   add("actual-row-join:"+term,generic.includes(term),"exact low011 rows and actual quotient joins");
 const support=by.SixEightSuccessorSupport.body;
 add("support-both-full-rows",support.includes("SmallLow011SelectedRows U L i")&&support.includes("SmallLow011SelectedRows U L j"),"no omitted actual row");
 add("support-derived-high011",support.includes("carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=1"),"derived current reflected011");
 add("support-linear-free-bits",support.includes("T i=16+a ∧ R i=13+2*a+b ∧ Q i=7+4*a+2*b+c"),"a/b/c remain actual carries");
 add("support-q-nine-thirteen",support.includes("9≤Q i ∧ Q i≤13"),"new actual Q restriction");
 add("support-no-extra-room",!support.includes("j+1<W"),"no unsupported terminal-width claim");
 add("support-next-u-bounds",support.includes("5≤U j ∧ U j≤16"),"all SAME phase alternatives retained");
 const phase=by.SixEightNextPhase.body;
 add("normal-phase-keeps-matched",phase.includes("nextBase≤9 ∧ Matched P W j nextBase ∧\n    U j=6+nextBase ∧ SixEightMatchedNextCase (Q i) nextBase"),"SAME index and base");
 add("lower-five-q-nine",phase.includes("Q i=9 ∧ LowerMismatch P W j ∧ U j=5"),"lower alternative not discarded");
 add("upper-sixteen-q-thirteen",phase.includes("Q i=13 ∧ UpperMismatch P W j ∧ U j=16"),"upper alternative not discarded");
 const scalar=by.six_eight_low011_ranges;
 add("scalar-next-cases-complete",U.compact(by.five_to_sixteen_cases.header).includes("u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16"),"twelve values");
 add("scalar-eight-current-cases",["a","b","c"].every(v=>by.eight_low011_scalar.body.includes("bit_cases "+v+" "+v+"Bit")),"three independent bits in source proof");
 add("scalar-ninety-six-source-cases",["d","e","f"].every(v=>scalar.body.includes("bit_cases "+v+" "+v+"Bit"))&&scalar.body.includes("subst t r a b c q <;> decide"),"12 x 2^3 source proof branches; no enumeration executed");
 add("scalar-current-typed-substitution",by.eight_low011_scalar.body.includes("subst t r q <;> decide"),"eight closed source proof branches");
 const scope=JSON.parse(files["SOURCE_SCOPE.json"]),dep=JSON.parse(files["DEPENDENCY_AND_DEDUP.json"]);
 add("source-only-status",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.independent_source_review==="PENDING"&&scope.native_verification==="PENDING_ROOT_SERIALIZED_VERIFICATION","no self-admission");
 add("dedup-232-qualified",dep.dedup[0].qualification.includes("reflected R=0")&&dep.dedup[0].qualification.includes("reflected R=1"),"U7 result not transplanted");
 add("dedup-234-qualified",dep.dedup[1].qualification.includes("Following U9 only")&&dep.dedup[1].imported===false,"U9 source is not an accepted provider");
 add("global196-unresolved",scope.global196_status==="UNRESOLVED"&&!scope.finite_return_claim&&!scope.canonical_reset_claim,"only one-step SAME-witness refinement");
 return {schema:"p196-source235-author-current-data-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAILED",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Fresh235 structural/type/current-body checks only",independent_review:false,lean_execution:0,provider_execution:0,old_source_suites:0,scalar_enumeration:0};
}
