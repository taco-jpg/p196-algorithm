function reviewSource245(I){
 const H=new Function(I.hash_code)();
 const U=new Function(I.type_utilities+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
 const mk=new Function(I.strict_utilities+";return makeStrictReview;")();
 const S=I.source,A=I.audit,D=U.decls(S),L=U.decls(A),R=Object.fromEntries(Object.entries(I.references).map(([k,v])=>[k,U.decls(v)]));
 const C=[],details={};
 const fp=x=>H.fingerprint(x),compact=s=>s.replace(/\s+/g," ").trim();
 const by=(arr,n)=>{const a=arr.filter(d=>d.name===n);if(a.length!==1)throw Error("Nonunique "+n);return a[0];};
 const check=(id,pass,evidence)=>C.push({id,pass:pass===true,evidence});
 const eq=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 for(const r of I.retained_member_checks)check("current.whole.intake."+r.path,r.pass,{expected:r.expected,actual:r.actual,qualification:"Completed current245 whole-member intake retained without rehash."});
 eq("current.intake.count",I.retained_member_checks.length,I.expected_member_count);
 eq("source.exact.pin",fp(S),I.expected_source);eq("audit.exact.pin",fp(A),I.expected_audit);
 for(const [path,expected]of Object.entries(I.sidecar_expected))eq("current.sidecar."+path,fp(I.sidecars[path]).git_blob_sha1,expected);
 eq("source.imports",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111FourLowerFiniteExit","HeadTenTransientReflectedCarries"]);
 eq("audit.imports",[...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111FourSmallBaseFutureFilter"]);
 for(const[label,raw]of [["source",S],["audit",A]]){
  check(label+".strict.settings",raw.includes("set_option autoImplicit false")&&raw.includes("set_option Elab.async false")&&raw.includes("set_option maxRecDepth 2048")&&raw.includes("set_option maxHeartbeats 8000000"));
  check(label+".no.proof.escape",!/\b(sorry|admit|sorryAx|axiom|unsafe)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
  check(label+".no.linter.disable",!/set_option\s+linter/.test(raw));
 }
 const names=["row_bit","row_high","row_low","row_ng","low100_high000_forces_one","inside_extended","small_base_of_values","small_not_two","small_not_four","small_base_bound","matched_next_upper_bound","lower_next_upper_bound","maximum_not_matched","maximum_not_lower","exit_small_balances","low100_small_base_reflected_cut","small_exit_q_bounds","low100_high000_small","low100_maximum_rows","SmallBaseMaximumNextRows","SmallBaseExitFutureSupport","LowerFourFirstMatchedExitWithSmallBases","same_lower_four_small_base_existing_exit","same_small_low110_four_six_eleven_small_base_refinement"];
 eq("complete.declaration.order",D.map(x=>x.name),names);
 const pubs=D.filter(d=>d.kind==="theorem"&&!d.private);
 eq("public.endpoints",pubs.map(x=>x.name),names.slice(-2));
 eq("public.full.arities",pubs.map(x=>U.telescope(x.header).args.length),[17,17]);
 eq("literal.endpoints",L.map(x=>x.name),pubs.map(x=>"literal_"+x.name));
 eq("literal.full.arities",L.map(x=>U.telescope(x.header).args.length),[17,17]);
 for(const n of ["row_bit","row_high","row_low","row_ng"]){
  const d=by(D,n),p=by(R.parent242,n);
  eq("reused.row.header."+n,d.header,p.header);eq("reused.row.body."+n,d.body,p.body);
 }
 for(const n of ["low100_high000_forces_one","inside_extended"]){
  const d=by(D,n),p=by(R.reviewed244,n);
  eq("reused.scalar.header."+n,d.header,p.header);eq("reused.scalar.body."+n,d.body,p.body);
 }
 const defs=["Matched","LowerMismatch","UpperMismatch","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","LowerFourRunState","LowerFourMatchedExit","LowerFourFirstMatchedExit","SmallBaseMaximumNextRows","SmallBaseExitFutureSupport","LowerFourFirstMatchedExitWithSmallBases"];
 const all=[...D,...R.parent242,...R.phase,...R.survivor,...R.matched];
 const bound=defs.map(n=>by(all.filter(d=>d.kind==="def"),n)),Q=mk(U,bound);
 eq("literal.project.definition.count",Object.keys(Q.templates).length,15);
 details.definition_bindings=bound.map(d=>({name:d.name,header:d.header,body:d.body,fragment_digest_only:fp(d.header+":="+d.body)}));
 details.full_literal_pairs=[];
 for(const d of pubs){
  const lit=by(L,"literal_"+d.name),a=Q.binders(d.header),b=Q.binders(lit.header);
  eq("literal.argument.names."+d.name,a.args,b.args);
  const flat=t=>t.groups.flatMap(g=>g.names.map(name=>({name,type:g.type})));
  const aa=flat(a),bb=flat(b),types=[];
  for(let j=0;j<aa.length;j++){
   const p=Q.compare(aa[j].type,bb[j].type);
   check("literal.input."+d.name+"."+aa[j].name,p.pass,{source:aa[j].type,literal:bb[j].type,expanded_digest_only:fp(JSON.stringify(p.source_ast))});
   types.push({name:aa[j].name,source:aa[j].type,literal:bb[j].type,pass:p.pass});
  }
  const p=Q.compare(a.result,b.result);
  check("literal.entire.result."+d.name,p.pass,{source_ast_digest_only:fp(JSON.stringify(p.source_ast)),literal_ast_digest_only:fp(JSON.stringify(p.literal_ast)),source_expansions:p.source_expansions});
  eq("literal.project.predicates.remaining."+d.name,p.literal_expansions.length,0);
  details.full_literal_pairs.push({source:d.name,literal:lit.name,inputs:types,result:{source:a.result,literal:b.result,source_ast:p.source_ast,literal_ast:p.literal_ast,pass:p.pass}});
  eq("literal.direct.full.application."+d.name,compact(lit.body),"by exact "+d.name+" "+a.args.join(" "));
 }
 const parent=by(R.parent242,"same_small_low110_four_six_eleven_lower_finite_exit"),wrapper=pubs[1],core=pubs[0];
 const pt=Q.binders(parent.header),wt=Q.binders(wrapper.header),ct=Q.binders(core.header);
 eq("wrapper.original17.argument.names",wt.args,pt.args);
 eq("wrapper.original17.whole.telescope",wrapper.header.slice(wrapper.header.indexOf("("),wrapper.header.lastIndexOf(":\n")),parent.header.slice(parent.header.indexOf("("),parent.header.lastIndexOf(":\n")));
 eq("wrapper.entire.parent.left",Q.expanded(wt.result).ast.left,Q.expanded(pt.result).ast);
 eq("core.entire.selected.exit.left",Q.expanded(ct.result).ast.left,Q.expanded("LowerFourMatchedExit P U W L finish").ast);
 const oldExit=by(R.parent242,"LowerFourFirstMatchedExit"),newExit=by(D,"LowerFourFirstMatchedExitWithSmallBases");
 const added=" ∧\n    (U (finish+1)=10 ∨ U (finish+1)=11 →\n      ∃ base,SmallBaseExitFutureSupport P U W L (finish+1) base)";
 check("same.first.exit.unique.append",newExit.body.endsWith(added));
 eq("same.first.exit.whole.inverse",newExit.body.slice(0,-added.length),oldExit.body);
 check("same.finish.trace.construction",compact(wrapper.body).includes("obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ := previous.2 qFour uSix qEleven")&&compact(wrapper.body).includes("exact ⟨finish,afterStart,finishRoom,allFrames,laterNines,refined.1,refined.2⟩"));
 eq("parent.call.once",(wrapper.body.match(/same_small_low110_four_six_eleven_lower_finite_exit/g)||[]).length,1);
 eq("new.refinement.call.once",(wrapper.body.match(/same_lower_four_small_base_existing_exit/g)||[]).length,1);
 const ref=by(R.reflected,"same_head_ten_upper_reflected_zero"),refTel=Q.binders(ref.header);
 eq("accepted.reflected13.names",refTel.args,["P","U","W","L","i","hP","hU","hLW","hGrowP","hPU","hP0","hi","upper"]);
 eq("accepted.reflected13.source",fp(I.references.reflected),I.expected_reflected_source);
 eq("accepted.reflected13.complete.header",compact(ref.header),compact(I.expected_reflected_header));
 check("accepted.reflected13.result",Q.compare(refTel.result,"carry U (L-(i+1))=0").pass);
 const adm=JSON.parse(I.accepted_admission);
 eq("accepted.admission.status",adm.status,"THREE_PASS_COMPONENT");
 eq("accepted.admission.module",adm.module,"HeadTenTransientReflectedCarries");
 eq("accepted.admission.source",adm.source_binding,fp(I.references.reflected));
 eq("accepted.admission.saved.sessions",[adm.saved_compile_default_replay_session,adm.successful_full_audit_session],[45161,50425]);
 eq("accepted.reflected.call.once",(core.body.match(/same_head_ten_upper_reflected_zero/g)||[]).length,1);
 check("accepted.reflected.call.exact13",compact(core.body).includes("same_head_ten_upper_reflected_zero P U W L k hP hU hLW hGrowP hPU hP0 room (upperAtMaximum maximum)"));
 check("upper.only.after.phase",core.body.indexOf("have upperAtMaximum")<core.body.indexOf("have upperZero")&&compact(core.body).includes("maximum_not_matched base nextBase (U k) bound emission maximum")&&compact(core.body).includes("maximum_not_lower base (U k) lower.2 maximum"));
 check("same.original.base.returned",compact(core.body).includes("exact ⟨base,small,matched,uSum,tForm,rForm,qForm"));
 const support=by(D,"SmallBaseExitFutureSupport"),maxRows=by(D,"SmallBaseMaximumNextRows");
 const sp=compact(support.body);
 check("support.inherited.room.only",sp.includes("k<W")&&!sp.includes("k+1<W"));
 check("support.retains.minimum.zero",sp.includes("U k≤1")&&!sp.includes("1≤U k"));
 check("support.no.caller.room",!ct.args.includes("room")&&!wt.args.includes("room"));
 for(const [id,frag]of Object.entries(I.expected_support_fragments))check("support."+id,sp.includes(compact(frag)),{expected:frag});
 eq("maximum.rows.full.body",compact(maxRows.body),compact(I.expected_maximum_rows_body));
 for(const[n,expected]of Object.entries(I.scalar_results)){
  const d=by(D,n);
  check("scalar.entire.conclusion."+n,Q.compare(U.telescope(d.header).result,expected).pass,{actual:U.telescope(d.header).result,expected});
 }
 check("minimum.keeps.zero.case",compact(by(D,"low100_high000_small").body).includes("by_cases uZero : u=0"));
 check("minimum.physical.recurrences",compact(core.body).includes("simpa only [uAfter,uDiv] using row_low U k")&&compact(core.body).includes("simpa only [tAfter,Nat.add_zero,tDiv] using row_low T k")&&compact(core.body).includes("simpa only [rAfter,Nat.add_zero,rDiv] using row_low R k"));
 check("maximum.actual.free.bits",sp.includes("x≤1 ∧ y≤1 ∧ z≤1")&&compact(maxRows.body).includes("Q k=4+4*x+2*y+z")&&compact(maxRows.body).includes("Q k=12+2*y+z"));
 const before="(highT : (t+y)/10=0) (highR : (r+z)/10=0)",after="(_highT : (t+y)/10=0) (_highR : (r+z)/10=0)";
 eq("prefreeze.whole.forward",fp(I.initial_source.replace(before,after)),fp(S));
 eq("prefreeze.whole.inverse",fp(S.replace(after,before)),fp(I.initial_source));
 eq("prefreeze.unique.header.span",I.initial_source.split(before).length-1,1);
 const initialD=U.decls(I.initial_source),changed=by(D,"low100_maximum_rows"),initialChanged=by(initialD,"low100_maximum_rows");
 eq("prefreeze.private.proof.body.unchanged",changed.body,initialChanged.body);
 eq("prefreeze.private.propositions.positions",changed.header.replaceAll("_highT","highT").replaceAll("_highR","highR"),initialChanged.header);
 for(const p of pubs)eq("prefreeze.public.header."+p.name,p.header,by(initialD,p.name).header);
 const parentPeer=JSON.parse(I.parent_peer),copiedPeer=JSON.parse(I.copied244_peer);
 eq("parent242.exact.source.peer",parentPeer.source.git_blob_sha1,fp(I.references.parent242).git_blob_sha1);
 eq("parent242.exact.full.audit.peer",parentPeer.full_literal_audit.git_blob_sha1,fp(I.parent_audit).git_blob_sha1);
 eq("parent242.prior.coverage",[parentPeer.actual_current_comparisons,parentPeer.manual_assessments],[132,20]);
 check("parent242.source.only",parentPeer.status==="PASS_CURRENT_SOURCE_ONLY_NATIVE_REQUIRED");
 eq("copied244.exact.source.peer",copiedPeer.source.git_blob_sha1,fp(I.references.reviewed244).git_blob_sha1);
 eq("copied244.prior.coverage",[copiedPeer.current_comparisons.total,copiedPeer.independent_mathematical_and_type_assessments],[189,21]);
 check("copied244.source.only",copiedPeer.status==="PASS_CURRENT_SOURCE_ONLY_NATIVE_REQUIRED");
 eq("reflected.admission.complete.pin",fp(I.accepted_admission),I.expected_admission);
 const query=raw=>raw.split("\n").filter(x=>/^#(check|print axioms) /.test(x));
 const sq=pubs.flatMap(d=>["#check "+d.name,"#print axioms "+d.name]),aq=L.flatMap(d=>["#check "+d.name,"#print axioms "+d.name]);
 eq("source.ordered.queries",query(S),sq);eq("literal.ordered.queries",query(A),aq);
 details.public_queries={source:sq,audit:aq};
 check("source.status.qualification",S.includes("SOURCE_ONLY_UNCOMPILED"));
 return{schema:"p196-source245-independent-current-comparisons-v1",status:C.every(x=>x.pass)?"PASS_CURRENT_STATIC_DATA":"FINDINGS_REQUIRE_REVIEW",comparisons:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,details,author173_executed:false,historical_suites_executed:false,native:false,provider:false};
}
