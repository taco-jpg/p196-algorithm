function verifySource240(F,I,H) {
 const U=new Function(F["tools/TYPE_UTILITIES.js"]+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets,balanced,compact};")();
 const make=new Function(F["tools/STRICT_TYPE_UTILITIES.js"]+";return makeStrictReview;")();
 const sourcePath="draft/OneEightLow111FourMiddleSuccessor.lean",auditPath="draft/OneEightLow111FourMiddleSuccessorAudit.lean";
 const source=F[sourcePath],audit=F[auditPath],ds=U.decls(source),da=U.decls(audit);
 const parent=U.decls(F["reference/SmallSurvivorSource.lean"]);
 const ancestor=U.decls(F["reference/ActualAncestorPhaseClosure.lean"]);
 const matched=U.decls(F["reference/NineMatchedAncestorPorts.lean"]);
 const pre=U.decls(F["reference/Source238Preimage.lean"]);
 const byName=xs=>Object.fromEntries(xs.map(x=>[x.name,x]));
 const S=byName(ds),A=byName(da),P=byName(parent),Anc=byName(ancestor),Mat=byName(matched),Pre=byName(pre);
 const definitions=[...ds.filter(x=>x.kind==="def"),...parent.filter(x=>x.kind==="def"),Mat.Matched,Anc.LowerMismatch,Anc.UpperMismatch];
 const strict=make(U,definitions),out=[],types=[];
 const add=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fingerprint=t=>H.fingerprint(t);
 const pinEq=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 for(const row of I.members)add("whole_candidate."+row.path,typeof F[row.path]==="string"&&pinEq(fingerprint(F[row.path]),row));
 add("complete16",I.member_count===16&&I.members.length===16&&Object.keys(F).length===16);
 add("source_pin",fingerprint(source).git_blob_sha1==="340168fc9c8aadef9aaf96da9d0f8557f80c02dc");
 add("audit_pin",fingerprint(audit).git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 add("sole_import",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111SmallSurvivorSuccessor"]));
 add("audit_import",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111FourMiddleSuccessor"]));
 add("accepted228_source_exact",fingerprint(F["reference/SmallSurvivorSource.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 add("public2_private10_defs6",ds.filter(x=>x.kind==="theorem"&&!x.private).length===2&&ds.filter(x=>x.private).length===10&&ds.filter(x=>x.kind==="def").length===6);
 add("all15_expanded_definitions",definitions.length===15&&new Set(definitions.map(x=>x.name)).size===15);
 const listedDefs=byName(U.decls(F["LITERAL_DEFINITIONS.lean.txt"]));
 const origins=JSON.parse(F["LITERAL_DEFINITION_ORIGINS.json"]);
 for(const d of definitions){
  add("definition_body."+d.name,listedDefs[d.name]?.block===d.block);
  const origin=origins.find(x=>x.name===d.name);
  add("definition_origin."+d.name,origin&&U.decls(F[origin.path]).some(x=>x.name===d.name&&x.block===d.block)&&pinEq(origin.pin,fingerprint(d.block)));
 }
 const names=["same_four_middle_low011_support","same_small_low110_four_middle_reduction"];
 const arities=[18,17];
 for(let z=0;z<names.length;z++){
  const n=names[z],s=S[n],a=A["literal_"+n],bs=strict.binders(s.header),ba=strict.binders(a.header);
  add("arity."+n,bs.args.length===arities[z]&&ba.args.length===arities[z]);
  add("binder_names."+n,eq(bs.args,ba.args));
  add("binder_groups."+n,bs.groups.length===ba.groups.length);
  let argCount=0;
  for(let k=0;k<bs.groups.length;k++){
   const sg=bs.groups[k],ag=ba.groups[k],result=strict.compare(sg.type,ag.type);
   add("binder_shape."+n+"."+k,eq(sg.names,ag.names)&&sg.delimiter===ag.delimiter);
   for(const variable of sg.names){
    add("complete_input_type."+n+"."+variable,result.pass);
    types.push({theorem:n,kind:"input",variable,source:sg.type,literal:ag.type,pass:result.pass,source_expansions:result.source_expansions,literal_expansions:result.literal_expansions});
    argCount++;
   }
  }
  add("input_count."+n,argCount===arities[z]);
  const result=strict.compare(bs.result,ba.result);
  add("complete_result."+n,result.pass);
  types.push({theorem:n,kind:"result",source:bs.result,literal:ba.result,pass:result.pass,source_ast:result.source_ast,literal_ast:result.literal_ast,source_expansions:result.source_expansions,literal_expansions:result.literal_expansions});
  add("literal_application."+n,U.compact(a.body)==="by exact "+n+" "+bs.args.join(" "));
  add("no_named_props_in_literal."+n,!definitions.some(d=>new RegExp("\\b"+d.name+"\\b").test(a.header)));
 }
 const parentDecl=P.same_small_low110_surviving_next_support,wrapper=S.same_small_low110_four_middle_reduction;
 const parentTel=strict.binders(parentDecl.header),wrapperTel=strict.binders(wrapper.header);
 add("original17_names",eq(parentTel.args,wrapperTel.args));
 add("original17_telescope_exact",U.telescope(parentDecl.header).telescope===U.telescope(wrapper.header).telescope);
 const wrapperResult=U.leanTypeAST(wrapperTel.result);
 add("whole_parent_left",wrapperResult.op==="∧"&&eq(wrapperResult.left,U.leanTypeAST(parentTel.result)));
 add("original_parent_exact_call",wrapper.body.includes("same_small_low110_surviving_next_support\n    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"));
 add("same_parent_retained",wrapper.body.includes("refine ⟨previous,?_⟩"));
 add("same_returnedBase",wrapper.body.includes("obtain ⟨returnedBase,_lower,_upper,nextMatched,emission⟩ := q4 qFour")&&wrapper.body.includes("exact ⟨returnedBase,selectedBase,"));
 add("no_source238_import",!source.includes("import OneEightLow111TwelveMiddleSuccessor"));
 const copied=["row_bit","row_high","row_low","row_ng","room_after_nonhead","head_ten_next_low_zero","reflected_eleven_low01_range","five_six_low011_scalar","low010_high000_at_least_two"];
 for(const n of copied)add("reused_private_exact."+n,S[n].block===Pre[n].block);
 add("new_high_bound15",S.low010_high110_bounded.header.includes("(uBound : u≤15)")&&S.low010_high110_bounded.header.includes("u=15 ∧ t=10+a"));
 const rawCommands=t=>[...t.matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]);
 const sourceCommands=names.flatMap(n=>["#check "+n,"#print axioms "+n]);
 const auditCommands=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
 add("source_queries4",eq(rawCommands(source),sourceCommands));
 add("audit_queries4",eq(rawCommands(audit),auditCommands));
 add("audit2full_theorems",da.length===2&&da.every(x=>x.kind==="theorem"&&!x.private));
 add("source_namespace_close",source.trimEnd().endsWith("end P196.Research.OneEightLow111FourMiddleSuccessor"));
 add("audit_namespace_close",audit.trimEnd().endsWith("end P196.Research.OneEightLow111FourMiddleSuccessorAudit"));
 add("no_holes_or_native_decide",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(source+"\n"+audit));
 add("autoImplicit_false",source.includes("set_option autoImplicit false")&&audit.includes("set_option autoImplicit false"));
 add("no_extra_imported_future",!/\b(FutureBoundary|CanonicalNineFuture|RunFrame)\b/.test(source+"\n"+audit));
 add("actual_current_row_arguments",source.includes("row_ng T L i hT iL hcT")&&source.includes("row_ng R L i hR iL hcR"));
 add("actual_next_row_arguments",source.includes("row_ng T L j hT jL hcT")&&source.includes("row_ng R L j hR jL hcR"));
 add("ancestor_step_base_bound",source.includes("hP room hGrowP hPU (by omega) matched).2")&&Anc.same_matched_ancestor_phase_step.header.includes("(hBase : base ≤ 9)"));
 add("derived_notHead_room",source.includes("room_after_nonhead P W i hP inside hP0 notHead"));
 add("minimum_keeps_lower",S.FourMiddleMinimum.body.includes("(base=5 ∧ LowerMismatch P W j)"));
 add("maximum_keeps_matched9_U14",S.FourMiddleMaximum.body.includes("(base=5 ∧ Matched P W j 9 ∧ U j=14)"));
 add("maximum_keeps_upper15",S.FourMiddleMaximum.body.includes("base=5 ∧ UpperMismatch P W j ∧ U j=15"));
 add("upper15_room_from_P9",source.includes("have pjNine : P j=9 := endpoint.2.1")&&source.includes("room_after_nonhead P W j hP room hP0 pjNotHead"));
 add("reflected_R_free_at_maximum",S.FourMiddleMaximum.body.includes("let c := carry R (L-(j+1))")&&S.FourMiddleMaximum.body.includes("Q j=c"));
 add("no_forced_na1_in_fifteen_case",!source.slice(source.indexOf("· obtain ⟨uFifteen")).includes("roomAfterOne"));
 const before=F["history/INITIAL_SOURCE_DRAFT.lean"];
 const beforeSpan="      · omega\n      · exact four";
 const afterSpan="      · obtain ⟨uTwo,_rest⟩ := small\n        omega\n      · exact four";
 add("prefreeze_span_unique",before.split(beforeSpan).length-1===1&&source.split(afterSpan).length-1===1);
 add("prefreeze_whole_forward",before.replace(beforeSpan,afterSpan)===source);
 add("prefreeze_whole_inverse",source.replace(afterSpan,beforeSpan)===before);
 const initialByName=byName(U.decls(before));
 for(const d of ds)add("prefreeze_header_exact."+d.name,d.header===initialByName[d.name]?.header);
 for(const d of ds.filter(x=>x.name!=="same_four_middle_low011_support"))add("prefreeze_other_body_exact."+d.name,d.body===initialByName[d.name]?.body);
 const report=JSON.parse(F["AUTHOR_SOURCE_REPORT.json"]);
 add("source_only_honest",report.status==="SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_AND_NATIVE_REQUIRED"&&report.native===0&&report.independent_peer===null&&report.global_p196==="UNRESOLVED");
 return {comparisons:out,type_comparisons:types,counts:{inputs:types.filter(x=>x.kind==="input").length,results:types.filter(x=>x.kind==="result").length},definition_names:definitions.map(x=>x.name),copied_helpers:copied,arithmetic_normalizations:0};
}