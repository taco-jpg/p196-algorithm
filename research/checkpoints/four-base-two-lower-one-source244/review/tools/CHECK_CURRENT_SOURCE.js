function reviewSource244(I){
  const H=new Function(I.hash_code)();
  const U=new Function(I.type_utilities+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
  const mk=new Function(I.strict_utilities+";return makeStrictReview;")();
  const F=I.files,S=F["source/OneEightLow111FourBaseTwoLowerOne.lean.txt"],
    A=F["source/OneEightLow111FourBaseTwoLowerOneLiteralAudit.lean.txt"];
  const D=U.decls(S),L=U.decls(A),R=Object.fromEntries(Object.entries(I.references).map(([k,v])=>[k,U.decls(v)]));
  const C=[],details={};
  function check(id,pass,evidence){C.push({id,pass:pass===true,evidence});}
  function eq(id,a,b){check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
  const fp=x=>H.fingerprint(x),compact=s=>s.replace(/\s+/g," ").trim();
  const by=(arr,name)=>{const x=arr.filter(d=>d.name===name);if(x.length!==1)throw Error("Nonunique declaration "+name);return x[0];};
  for(const r of I.retained_member_checks)check("retained.current.whole."+r.path,r.pass,{origin:"Completed current intake, retained without rehash",expected:r.expected,actual:r.actual});
  eq("custody.retained.member.count",I.retained_member_checks.length,21);
  for(const [p,expected]of Object.entries(I.sidecar_expected))eq("custody.sidecar."+p,fp(I.sidecars[p]).git_blob_sha1,expected);
  eq("source.pin",fp(S),I.source_expected);
  eq("audit.pin",fp(A),I.audit_expected);
  eq("source.imports",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111FourLowerFiniteExit"]);
  eq("audit.imports",[...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111FourBaseTwoLowerOne"]);
  for(const [label,raw]of [["source",S],["audit",A]]){
    check(label+".strict.options",raw.includes("set_option autoImplicit false")&&raw.includes("set_option Elab.async false")&&raw.includes("set_option maxRecDepth 2048")&&raw.includes("set_option maxHeartbeats 8000000"));
    check(label+".no.proof.escape",!/\b(sorry|admit|sorryAx|axiom|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
    check(label+".no.linter.disable",!/set_option\s+linter/.test(raw));
  }
  const expectedNames=["row_bit","row_high","row_low","row_ng","room_after_nonhead","inside_extended","base_of_twelve","two_not_small","two_not_four","matched_two_positive","lower_two_positive","upper_two_positive","one_not_matched_two","one_not_upper_two","low100_high000_forces_one","ten_sum_not_zero_high","nine_zero_low_future","lower_one_future_cases","LowerOneZeroReflectedFuture","BaseTwoLowerOneSupport","LowerFourFirstMatchedExitWithBaseTwo","lower_zero_low_zero_reflected_future","same_lower_four_base_two_existing_exit","same_small_low110_four_six_eleven_base_two_refinement"];
  eq("declarations.complete.order",D.map(x=>x.name),expectedNames);
  const publics=D.filter(d=>d.kind==="theorem"&&!d.private);
  eq("public.names",publics.map(x=>x.name),expectedNames.slice(-2));
  eq("public.arities",publics.map(x=>U.telescope(x.header).args.length),[17,17]);
  eq("audit.names",L.map(x=>x.name),publics.map(x=>"literal_"+x.name));
  eq("audit.arities",L.map(x=>U.telescope(x.header).args.length),[17,17]);
  for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"]){
    const a=by(D,n),b=by(R.parent242,n);
    eq("reused.helper.header."+n,a.header,b.header);
    eq("reused.helper.body."+n,a.body,b.body);
  }
  const initial=F["history/INITIAL_UNFROZEN_AUTHOR_DRAFT.lean.txt"];
  const forward=initial.replaceAll("room_after_nonhead P U W","room_after_nonhead P W").replace("(xBit : x≤1)","(_xBit : x≤1)");
  eq("prefreeze.forward.complete",fp(forward),fp(S));
  const inverse=S.replaceAll("room_after_nonhead P W","room_after_nonhead P U W").replace("(_xBit : x≤1)","(xBit : x≤1)");
  eq("prefreeze.inverse.complete",fp(inverse),fp(initial));
  eq("prefreeze.room.site.count",(initial.match(/room_after_nonhead P U W/g)||[]).length,2);
  eq("prefreeze.underscore.site.count",(S.match(/\(_xBit : x≤1\)/g)||[]).length,1);
  const old=U.decls(initial);
  eq("prefreeze.declaration.names",old.map(x=>x.name),D.map(x=>x.name));
  for(const d of D){
    const p=by(old,d.name);
    if(d.name!=="nine_zero_low_future")eq("prefreeze.unchanged.header."+d.name,d.header,p.header);
    if(!["lower_zero_low_zero_reflected_future","same_lower_four_base_two_existing_exit"].includes(d.name))eq("prefreeze.unchanged.body."+d.name,d.body,p.body);
  }
  const definitionNames=["Matched","LowerMismatch","UpperMismatch","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","LowerFourRunState","LowerFourMatchedExit","LowerFourFirstMatchedExit","LowerOneZeroReflectedFuture","BaseTwoLowerOneSupport","LowerFourFirstMatchedExitWithBaseTwo"];
  const all=[...D,...Object.values(R).flat()];
  const definitions=definitionNames.map(n=>by(all.filter(x=>x.kind==="def"),n));
  const Q=mk(U,definitions);
  details.definition_bindings=definitions.map(d=>({name:d.name,header:d.header,body:d.body,fragment_digest_only:fp(d.header+":="+d.body)}));
  eq("templates.bound.count",Object.keys(Q.templates).length,15);
  const pairs=[];
  for(const d of publics){
    const a=by(L,"literal_"+d.name),st=Q.binders(d.header),lt=Q.binders(a.header);
    eq("literal.argument.names."+d.name,st.args,lt.args);
    const flat=t=>t.groups.flatMap(g=>g.names.map(name=>({name,type:g.type})));
    const ss=flat(st),ll=flat(lt),types=[];
    for(let j=0;j<ss.length;j++){
      const r=Q.compare(ss[j].type,ll[j].type);
      check("literal.input."+d.name+"."+j+"."+ss[j].name,r.pass,{source:ss[j].type,literal:ll[j].type,expanded_digest_only:fp(JSON.stringify(r.source_ast))});
      types.push({name:ss[j].name,source:ss[j].type,literal:ll[j].type,pass:r.pass});
    }
    const result=Q.compare(st.result,lt.result);
    check("literal.whole.result."+d.name,result.pass,{source_ast_digest_only:fp(JSON.stringify(result.source_ast)),literal_ast_digest_only:fp(JSON.stringify(result.literal_ast)),source_expansions:result.source_expansions});
    eq("literal.no.unexpanded.project.predicates."+d.name,result.literal_expansions.length,0);
    pairs.push({source:d.name,literal:a.name,input_types:types,result:{source:st.result,literal:lt.result,source_ast:result.source_ast,literal_ast:result.literal_ast,pass:result.pass}});
  }
  details.literal_pairs=pairs;
  const wrapper=publics[1],core=publics[0],parent=by(R.parent242,"same_small_low110_four_six_eleven_lower_finite_exit");
  const wt=Q.binders(wrapper.header),pt=Q.binders(parent.header),ct=Q.binders(core.header);
  eq("wrapper.original17.names",wt.args,pt.args);
  eq("wrapper.original17.headers",wrapper.header.slice(wrapper.header.indexOf("("),wrapper.header.lastIndexOf(":\n")),parent.header.slice(parent.header.indexOf("("),parent.header.lastIndexOf(":\n")));
  eq("wrapper.whole.parent.left",Q.expanded(wt.result).ast.left,Q.expanded(pt.result).ast);
  eq("core.whole.exit.left",Q.expanded(ct.result).ast.left,Q.expanded("LowerFourMatchedExit P U W L finish").ast);
  const oldExit=by(R.parent242,"LowerFourFirstMatchedExit"),newExit=by(D,"LowerFourFirstMatchedExitWithBaseTwo");
  const append=" ∧\n    (U (finish+1)=12 → BaseTwoLowerOneSupport P U W L (finish+1))";
  check("same.witness.definition.append.unique",newExit.body.endsWith(append));
  eq("same.witness.definition.complete.inverse",newExit.body.slice(0,-append.length),oldExit.body);
  check("wrapper.same.finish.trace.construction",compact(wrapper.body).includes("obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ := previous.2 qFour uSix qEleven")&&compact(wrapper.body).includes("exact ⟨finish,afterStart,finishRoom,allFrames,laterNines,refined.1,refined.2⟩"));
  eq("wrapper.parent.call.once",(wrapper.body.match(/same_small_low110_four_six_eleven_lower_finite_exit/g)||[]).length,1);
  eq("wrapper.refinement.call.once",(wrapper.body.match(/same_lower_four_base_two_existing_exit/g)||[]).length,1);
  check("core.guard.internal",compact(core.body).startsWith("by refine ⟨state,?_⟩ intro uTwelve"));
  const support=by(D,"BaseTwoLowerOneSupport"),future=by(D,"LowerOneZeroReflectedFuture");
  eq("support.correlated.case.form",compact(support.body).match(/\(\(a=0[\s\S]*?\)\) ∧/)?.[0],compact(I.expected_correlated_cases));
  check("support.only.actual.zero.guard",support.body.trim().endsWith("(a=0 → LowerOneZeroReflectedFuture P U W L k)"));
  for(const frag of ["n+1<W ∧ LowerMismatch P W n ∧ U n=9 ∧ T n=18","R n=16+y ∧ Q n=12+2*y+z","carry U n=0 ∧ carry T n=0 ∧ carry R n=0","carry U (L-n)=0 ∧ carry T (L-n)=1 ∧ carry R (L-n)=1","x=0 ∧ y≤1 ∧ z≤1","carry U (n+1)=0 ∧ carry T (n+1)=1 ∧ carry R (n+1)=1"])check("future.actual.field."+frag,compact(future.body).includes(frag));
  const zero=by(D,"lower_zero_low_zero_reflected_future");
  check("phase.matched.same.inlet",compact(core.body).includes("same_matched_ancestor_phase_step P U W j 2 hP room hGrowP hPU (by decide) matchedTwo"));
  check("phase.lower.same.inlet",compact(zero.body).includes("same_lower_ancestor_phase_step P U W k hP room hGrowP hPU lower"));
  eq("room.core.exact.application",(core.body.match(/room_after_nonhead[^\n]+/)||[])[0],"room_after_nonhead P W k hP room hP0 pNotHead");
  eq("room.future.exact.application",(zero.body.match(/room_after_nonhead[^\n]+/)||[])[0],"room_after_nonhead P W n hP room hP0 pNotHead");
  check("room.core.nonhead.after.lower",core.body.indexOf("have pNotHead")>core.body.indexOf("have lower :")&&core.body.includes("rw [lower.1]"));
  check("room.future.nonhead.after.lower",zero.body.indexOf("have pNotHead")>zero.body.indexOf("obtain ⟨atLower,uNine⟩")&&zero.body.includes("rw [atLower.1]"));
  for(const [n,expected]of Object.entries(I.scalar_results)){
    const d=by(D,n);
    check("scalar.full.conclusion."+n,Q.compare(U.telescope(d.header).result,expected).pass,{actual:U.telescope(d.header).result,expected});
  }
  const query=raw=>raw.split("\n").filter(x=>/^#(check|print axioms) /.test(x));
  const sourceQueries=publics.flatMap(d=>["#check "+d.name,"#print axioms "+d.name]),auditQueries=L.flatMap(d=>["#check "+d.name,"#print axioms "+d.name]);
  eq("source.ordered.queries",query(S),sourceQueries);eq("audit.ordered.queries",query(A),auditQueries);
  for(const [j,d]of L.entries())eq("literal.proof.direct.full.application."+d.name,compact(d.body),"by exact "+publics[j].name+" "+U.telescope(publics[j].header).args.join(" "));
  const peer=JSON.parse(F["reference/SOURCE242_GENUINE_REVIEW.json"]);
  eq("parent.peer.source",peer.source.git_blob_sha1,fp(I.references.parent242).git_blob_sha1);
  eq("parent.peer.full.audit",peer.full_literal_audit.git_blob_sha1,fp(F["reference/OneEightLow111FourLowerFiniteExitLiteralAudit.lean.txt"]).git_blob_sha1);
  eq("parent.peer.reused.coverage",[peer.actual_current_comparisons,peer.manual_assessments],[132,20]);
  check("parent.peer.source.only",peer.status==="PASS_CURRENT_SOURCE_ONLY_NATIVE_REQUIRED");
  check("source.no.canonical.export",!D.some(d=>!d.private&&/canonical|corridor/i.test(d.name)));
  details.public_queries={source:sourceQueries,audit:auditQueries};
  return {schema:"p196-source244-independent-current-comparisons-v1",status:C.every(x=>x.pass)?"PASS_CURRENT_STATIC_DATA":"FINDINGS_REQUIRE_REVIEW",comparisons:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,details,native:false,author_suite_executed:false,old_suites_executed:false};
}
