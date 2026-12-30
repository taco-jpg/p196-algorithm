function checkSource254(ctx){
 const rows=[],check=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=ctx.source,audit=ctx.audit,defs=makeDefinitions(ctx.definition_sources.concat([source]));
 const names=["same_lower_four_existing_exit_excludes_twelve","same_small_low110_four_six_eleven_base_two_excluded"];
 const parentNames=["same_lower_four_base_two_existing_exit","same_small_low110_four_six_eleven_base_two_refinement"];
 const query=(src)=>src.split("\n").filter(l=>/^#check |^#print axioms /.test(l));
 check("sole accepted244 import",eq(source.match(/^import .+$/gm),["import OneEightLow111FourBaseTwoLowerOne"]));
 check("two public original17 endpoints",(source.match(/^theorem /gm)||[]).length===2);
 check("two attributed private proof helpers",(source.match(/^private theorem /gm)||[]).length===2);
 check("one same-finish result predicate",(source.match(/^def /gm)||[]).length===1);
 check("source ordered four outputs",eq(query(source),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("full audit ordered four outputs",eq(query(audit),names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])));
 check("no admitted hole or new axiom",!/\b(sorry|admit|axiom|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 check("no new omega or search tactic",!/\b(omega|aesop|exact\?|apply\?)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 check("no new existence selector",!/\b(Classical\.choose|Exists\.choose|Nat\.find)\b/.test(source));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])
   check("source and audit option "+option,source.includes("set_option "+option)&&audit.includes("set_option "+option));
 const typeRecords=[];
 for(let k=0;k<names.length;k++){
  const n=names[k],sd=literalDeclaration(source,n),ad=literalDeclaration(audit,"literal_"+n),pd=literalDeclaration(ctx.source244,parentNames[k]);
  const sb=binders(sd.header),ab=binders(ad.header),pb=binders(pd.header),used=new Set();
  check(n+" source/literal/parent all17",sb.length===17&&ab.length===17&&pb.length===17);
  for(let i=0;i<17;i++){
   check(n+" exact caller binder name "+i,sb[i].name===pb[i].name);
   check(n+" exact caller input type "+sb[i].name,eq(canonicalAst(sb[i].type),canonicalAst(pb[i].type)));
   check(n+" literal binder name "+i,sb[i].name===ab[i].name);
   check(n+" full literal input type "+sb[i].name,eq(canonicalAst(expand(sb[i].type,defs,used)),canonicalAst(ab[i].type)));
  }
  const sourceResult=expand(parseLean(sd.result),defs,used),auditResult=parseLean(ad.result);
  check(n+" complete expanded result alpha-equivalence",eq(canonicalAst(sourceResult),canonicalAst(auditResult)));
  const call="exact "+n+" "+sb.map(x=>x.name).join(" ");
  check(n+" literal application exact",audit.includes(call));
  typeRecords.push({name:n,arity:17,used_definitions:[...used].sort(),source_result:canonicalAst(sourceResult),audit_result:canonicalAst(auditResult)});
 }
 const newCaller=parseLean(literalDeclaration(source,names[1]).result),oldCaller=parseLean(literalDeclaration(ctx.source244,parentNames[1]).result);
 check("entire accepted244 caller result is the first conjunct",newCaller.k==="op"&&newCaller.op==="∧"&&eq(canonicalAst(newCaller.a),canonicalAst(oldCaller)));
 const prior=defs.LowerFourFirstMatchedExitWithBaseTwo,now=defs.LowerFourFirstMatchedExitWithBaseTwoExcluded;
 check("same original five predicate parameters",eq(prior.params,now.params));
 check("same selected existential finish binder",prior.ast.k==="∃"&&now.ast.k==="∃"&&prior.ast.v===now.ast.v);
 check("whole old selected-finish body is retained",now.ast.body.k==="op"&&now.ast.body.op==="∧"&&eq(canonicalAst(now.ast.body.a,[now.ast.v]),canonicalAst(prior.ast.body,[prior.ast.v])));
 check("only U at that finish+1 is excluded",eq(canonicalAst(now.ast.body.b,[now.ast.v]),canonicalAst(parseLean("U (finish+1)≠12"),["finish"])));
 const a=ctx.uniformDraft.indexOf("theorem zero_incoming_excludes_lower"),b=ctx.uniformDraft.indexOf("theorem selected_base_two_exit_is_excluded");
 const helpers=ctx.uniformDraft.slice(a,b).replace(/^theorem /gm,"private theorem ");
 check("two Uniform proof bodies exact except private visibility",source.includes(helpers));
 check("exact defining carry recursion",source.includes("have transition : carry P (k+1)=(P k+carry P k)/10 := rfl"));
 check("closed arithmetic contradiction only",source.includes("exact (by decide : ¬ ((1:Nat)=(9+0)/10)) impossible"));
 check("same exit incoming carry field selected",source.includes("rcases first with ⟨_room,_base,_choices,_matched,_value,incoming,_rest⟩"));
 check("same next LowerMismatch selected",source.includes("have lower : LowerMismatch P W ((finish+1)+1) := after.2.1"));
 check("caller retains same selected witness and all six old fields",source.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,baseTwoSupport⟩"));
 check("caller reconstructs exact retained old body",source.includes("⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,baseTwoSupport⟩,?_⟩"));
 check("caller only consumes that existing conditional support",source.includes("P U W L finish atExit (baseTwoSupport twelve)"));
 check("same three original branch guards",source.includes("previous.2 qFour uSix qEleven"));
 check("current accepted244 exact source",fingerprint(ctx.source244).git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79");
 check("current accepted242 exact source",fingerprint(ctx.source242).git_blob_sha1==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
 const adm=JSON.parse(ctx.admission244);
 check("actual244 admission binds current source",adm.exact_source===fingerprint(ctx.source244).git_blob_sha1);
 check("actual244 admission binds unchanged full audit",adm.exact_audit==="471c469404e9d3a19ef0bff90d531942cfd51cb3");
 check("actual244 scope and admission status",adm.scope==="244r1"&&adm.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("actual LowerMismatch exposes nine and outgoing one",ctx.phaseSource.includes("A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"));
 check("actual242 same j outgoing-zero port",ctx.source242.includes("P j=base ∧ carry P (j+1)=0 ∧ carry P (W-j)=0 ∧ U j=base+10"));
 check("actual244 support is at k=j+1",ctx.source244.includes("let k := j+1\n  let a := carry U (L-(k+1))")&&ctx.source244.includes("k+1<W ∧ LowerMismatch P W k ∧ U k=1"));
 return {schema:"p196-source254-focused-author-current-checks-v1",status:rows.every(r=>r.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",comparison_count:rows.length,passing:rows.filter(r=>r.pass).length,rows,typeRecords,definition_count:Object.keys(defs).length,native:0,old_suites_executed:0};
}