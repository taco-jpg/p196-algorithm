function reviewSource282(x,R,H) {
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>same(a,b);
 const rs=x.origins,source=rs["source/OneEightLow111ZeroNineLow100FiniteExitCore.lean.txt"].body,audit=rs["source/OneEightLow111ZeroNineLow100FiniteExitCoreLiteralAudit.lean.txt"].body;
 const tb=JSON.parse(rs["TYPE_BINDINGS.json"].body),prior=JSON.parse(rs["reference/PRIOR_TYPE_BINDINGS.json"].body),desc=JSON.parse(x.descriptor.body),idx=JSON.parse(x.index.body),carrier=JSON.parse(x.carrier.body);
 const defs=tb.definitions,norm=R.normalizer(defs),plain=R.normalizer({});
 const parent=rs["reference/parent280_repair"].body,parentAudit=rs["reference/parent280_audit"].body;
 for(const e of idx.entries){const r=rs[e.path];check("whole_origin:"+e.path,!!r&&r.whole_readback&&r.standalone_whole_read&&same(H.fingerprint(r.body),e.pin),"Exact whole immutable source, metadata or existing direct dependency");}
 for(const f of carrier.files)check("carrier_member:"+f.path,rs[f.path].body===f.content&&same(rs[f.path].pin,f.pin),"Current carrier and standalone body agree");
 check("descriptor_source_audit",same(desc.source,rs["source/OneEightLow111ZeroNineLow100FiniteExitCore.lean.txt"].pin)&&same(desc.full_literal_audit,rs["source/OneEightLow111ZeroNineLow100FiniteExitCoreLiteralAudit.lean.txt"].pin),"Exact frozen candidate pair");
 check("reader_retained",tb.reader.text===prior.reader.text&&same(H.fingerprint(tb.reader.text),tb.reader.pin),"Retained lexical reader primitive, no old comparison suite invoked");
 const publicNames=["same_zero_nine_low100_has_finite_first_exit","same_selected_five_four_nine_has_finite_low100_return"],arities=[18,22],contracts={};
 for(let p=0;p<publicNames.length;p++){
  const name=publicNames[p],s=R.declaration(source,name),a=R.declaration(audit,"literal_"+name);contracts[name]={s,a};
  check("arity:"+name,s.groups.length===arities[p]&&a.groups.length===arities[p],"Complete generic18 or original22 telescope");
  check("binder_names:"+name,same(s.groups.map(g=>g.name),a.groups.map(g=>g.name)),"Ordered literal arguments");
  for(let i=0;i<s.groups.length;i++)check("literal_input:"+name+":"+i,eq(norm(s.groups[i].ast),norm(a.groups[i].ast)),s.groups[i].name+": full definition expansion with lexical alpha equivalence only");
  check("literal_result:"+name,eq(norm(s.resultAst),norm(a.resultAst)),"Entire result; no arithmetic normalization or dropped conjunct");
  const expected="by exact P196.Research.OneEightLow111ZeroNineLow100FiniteExit."+name+" "+s.groups.map(g=>g.name).join(" ");
  check("literal_direct_application:"+name,a.body.replace(/\s+/g," ").trim()===expected,"Literal theorem directly applies the exact public endpoint");
 }
 const generic=contracts[publicNames[0]].s,attached=contracts[publicNames[1]].s,literal=contracts[publicNames[1]].a;
 const parentName="same_selected_five_four_nine_returns_zero_or_lower",p=R.declaration(parent,parentName),pa=R.declaration(parentAudit,"literal_"+parentName);
 check("original22_name_order",same(attached.groups.map(g=>g.name),p.groups.map(g=>g.name)),"No added room, fuel, existence or reflected-Q caller premise");
 for(let i=0;i<p.groups.length;i++)check("parent_input:"+i,eq(norm(attached.groups[i].ast),norm(p.groups[i].ast))&&eq(norm(attached.groups[i].ast),norm(pa.groups[i].ast)),"Original actual280 source and full audit argument "+p.groups[i].name);
 check("whole_parent_source_left",attached.resultAst[0]==="op"&&attached.resultAst[1]==="∧"&&eq(norm(attached.resultAst[2]),norm(p.resultAst)),"Entire Source280 result is the left conjunct");
 check("whole_parent_literal_left",literal.resultAst[0]==="op"&&literal.resultAst[1]==="∧"&&eq(norm(literal.resultAst[2]),norm(pa.resultAst)),"Entire already-audited parent result retained literally");
 check("generic_exact18_inputs",same(generic.groups.map(g=>g.name),["P","U","W","L","start","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"]),"The frame is the only extra generic inlet; no caller-selected exit");
 const ownDefs=["ZeroNineLow100Frame","ZeroNineLow100Edge","ZeroNineLow100Exit","ZeroNineLow100FirstExit","FiveFourNineFiniteReturn"];
 for(const name of ownDefs){const d=R.defFrom(source,name);check("current_definition_params:"+name,same(d.params,defs[name].params),"All formal arguments");check("current_definition_body:"+name,eq(plain(d.ast),plain(defs[name].ast)),"Exact current source body, alpha equivalent only");}
 const pd=R.defFrom(parent,"FiveFourNineZeroOrLowerReturn");
 check("parent_result_definition",same(pd.params,defs.FiveFourNineZeroOrLowerReturn.params)&&eq(plain(pd.ast),plain(defs.FiveFourNineZeroOrLowerReturn.ast)),"Actual current parent physical row/phase fields");
 for(const name of ["Matched","Admissible","LowerMismatch","UpperMismatch","LowerFourMatchedExit","BaseOneElevenNineContinuation","BaseOneMatchedOneNextPorts","BaseOneFifteenNextPorts","FiveNonzeroScalarPorts","BaseOneFiveNonzeroNextPorts"]){
  check("retained_definition:"+name,same(defs[name].params,prior.definitions[name].params)&&eq(plain(defs[name].ast),plain(prior.definitions[name].ast)),"Exact retained definition template; actual parent full literal comparison separately checks its complete use");
 }
 const adm=R.defFrom(rs["reference/Foundation.lean.txt"].body,"Admissible"),lower=R.defFrom(rs["reference/phase"].body,"LowerMismatch"),upper=R.defFrom(rs["reference/phase"].body,"UpperMismatch");
 const definitionApply=(d,args)=>R.normalizer({Actual:d})(R.parse("Actual "+args));
 check("primitive_admissible_actual",eq(norm(R.parse("Admissible W P")),definitionApply(adm,"W P")),"Actual Foundation definition");
 check("primitive_lower_actual",eq(norm(R.parse("LowerMismatch P W i")),definitionApply(lower,"P W i")),"Actual defining phase source");
 check("primitive_upper_actual",eq(norm(R.parse("UpperMismatch P W i")),definitionApply(upper,"P W i")),"Actual defining phase source; map entry remains unused in public literals");
 check("matched_literal_formula",eq(norm(R.parse("Matched P W i base")),plain(R.parse("P i=base+9*carry P (W-i) ∧ carry P (i+1)=carry P (W-i)"))),"Exact accepted literal provenance; raw defining source not claimed");
 const rawDecl=(text,name)=>{const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(text);if(!m)throw Error("raw declaration "+name);const tail=text.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(tail);return tail.slice(0,n?n.index:tail.length).trim();};
 for(const name of ["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended","bit_cases"])check("exact_copied_helper:"+name,rawDecl(source,name)===rawDecl(parent,name),"Whole raw declaration copied; zero new mathematical credit");
 const allDecl=[...R.strip(source).matchAll(/^(private )?(theorem|def)\s+(\w+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3]}));
 check("declaration_inventory",allDecl.filter(d=>d.kind==="theorem"&&!d.private).length===2&&allDecl.filter(d=>d.kind==="theorem"&&d.private).length===25&&allDecl.filter(d=>d.kind==="def").length===5,"Exact two public endpoints/25 private helpers/five predicates");
 check("sole_current_parent_import",same(source.split("\n").filter(l=>l.startsWith("import ")),["import OneEightLow111FiveFourNineZeroOrLowerReturnCore"]),"No silent new supplier import");
 const qs=source.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l)),qa=audit.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 check("four_source_queries",same(qs,publicNames.flatMap(n=>["#check "+n,"#print axioms "+n])),"Exact4 source commands");
 check("four_literal_queries",same(qa,publicNames.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])),"Exact4 full-audit commands");
 check("forbidden_proof_shortcuts_absent",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(source)),"No added axiom or unverified proof shortcut");
 const step=R.declaration(source,"zero_nine_low100_step"),finite=generic.body,attach=attached.body;
 check("phase_supplier_exact_call",step.body.includes("same_matched_ancestor_phase_step P U W i base\n    hP jW hGrowP hPU (zero_or_nine_bound base bases) matched"),"Same P/U/W/i and internally derived room");
 const phaseApi=R.declaration(rs["reference/phase"].body,"same_matched_ancestor_phase_step");
 check("phase_supplier_header_11",phaseApi.groups.length===11&&same(phaseApi.groups.map(g=>g.name),["A","P","V","i","base","hA","hi","hGrowA","hAP","hBase","hMatch"]),"Actual phase API argument order");
 check("step_actual_Q_bounds",step.body.includes("change carry Q (L-j)=1 at qh")&&step.body.includes("exact row.symm.trans qh")&&step.body.includes("dBit uHigh tHigh rHigh qHigh tRow rRow qRow"),"Actual reflected-Q high equation is passed to the scalar helper");
 check("step_current_room",step.body.includes("room_after_nonhead P W i hP inside hP0 currentNotHead"),"No extra next-column assumption");
 check("step_exit_room",step.body.includes("room_after_nonhead P W j hP jW hP0 nextNotHead"),"Selected exit also strictly interior");
 check("step_alternating_edges",step.body.includes("exact Or.inl ⟨currentZero,nextMatch⟩")&&step.body.includes("exact Or.inr ⟨currentNine,nextMatch⟩"),"Both matched0-to9 and matched9-to0 edges retained");
 check("finite_strict_measure",finite.includes("induction fuel using Nat.strongRecOn")&&finite.includes("ih (W-(k+1)) smaller (k+1) rfl next"),"Strict W-k descent at the actual next index");
 check("finite_same_recursive_endpoint",finite.includes("⟨finish,Nat.le_trans (Nat.le_succ k) after,room,?_,?_,finalExit⟩"),"No replacement endpoint in recursive composition");
 check("finite_full_states_edges",finite.includes("states s (interval_after_start k s startBound first) endBound")&&finite.includes("edges s (interval_after_start k s startBound first) endBound"),"Full closed interval of frames and nonfinal edge interval");
 check("finite_immediate_endpoint",finite.includes("⟨k,Nat.le_refl k,room,?_,?_,exit⟩"),"Immediate first exit remains possible");
 check("finite_public_measure_internal",finite.includes("exact descend (W-start) start rfl state"),"No public fuel/existence hypothesis");
 check("single_exact_parent_call",(attach.match(/same_selected_five_four_nine_returns_zero_or_lower/g)||[]).length===1&&attach.includes("refine ⟨parent,?_⟩"),"Parent retained and invoked once");
 check("same_original_branch_guards",attach.includes("intro pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore")&&attach.includes("parent.2 pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore"),"Only existing conclusion guards used");
 check("same_selected_l_definition",attach.includes("let n := (((((finish+1)+1)+1)+1)+1)")&&attach.includes("let j := n+1\n  let k := j+1\n  let l := k+1"),"Original finish determines every subsequent physical index");
 check("actual_B_row_retained",attach.includes("change B l=Q l%10 at bRow")&&attach.includes("change Q k=9 at qNineK")&&attach.includes("change carry Q l=0 at qLow"),"Parent supplies precise B/Q relations");
 check("actual_reflected_Q_derived",attach.includes("change B l=(Q l+carry Q l)%10+(Q k+carry Q (L-l))%10 at growRow")&&attach.includes("nine_growing_reflected_one")&&attach.includes("nine_high_reflected_one"),"B9 and Q9 force preceding then reflected-after Q carry1");
 check("single_finite_supplier_same_l",(attach.match(/same_zero_nine_low100_has_finite_first_exit/g)||[]).length===1&&attach.includes("same_zero_nine_low100_has_finite_first_exit P U W L l")&&attach.includes("exact Or.inl ⟨matchedZero,finite⟩"),"Same selected frame and later finite endpoint retained");
 check("lower_branch_unchanged",attach.endsWith("· exact Or.inr lower"),"Original Lower/U8/T18/R17/Q14-or15 alternative remains intact");
 const reached=new Set(),visit=a=>{if(!Array.isArray(a))return;if(a[0]==="id"&&defs[a[1]]&&!reached.has(a[1])){reached.add(a[1]);visit(defs[a[1]].ast);}for(const v of a)if(Array.isArray(v))visit(v);};
 for(const {s}of Object.values(contracts)){s.groups.forEach(g=>visit(g.ast));visit(s.resultAst);}
 check("complete_reached_definition_scope",Object.keys(defs).length===16&&reached.size===15&&!reached.has("UpperMismatch"),"All15 reached definitions expanded; exact unusedUpperMismatch recorded");
 const ap=JSON.parse(rs["reference/parent280_current_peer"].body),ad=JSON.parse(x.parentAdmission.body);
 check("current_parent_source_peer",same(ap.source,rs["reference/parent280_repair"].pin)&&same(ap.full_literal_audit,rs["reference/parent280_audit"].pin)&&ap.counts.current_comparisons===93&&ap.counts.assessments===8,"Existing93/8 authority retained without rerun");
 check("late_actual_parent_admission",ad.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&ad.source.git_blob_sha1===rs["reference/parent280_repair"].pin.git_blob_sha1&&ad.full_literal_audit.git_blob_sha1===rs["reference/parent280_audit"].pin.git_blob_sha1&&ad.genuine_source_peer.git_blob_sha1===rs["reference/parent280_current_peer"].pin.git_blob_sha1&&ad.native.run_id===52774115695&&ad.native.job_id===163346113076,"Later actual admission is separate from the frozen parent's pending observation");
 check("native280_three_gates",same(ad.native.three_stages.map(s=>s.kind),["compile","default_replay","full_literal_audit"])&&ad.current_root_intake.failed===0&&ad.accepted_providers.compile===0&&ad.accepted_providers.replay===0,"No current reviewer provider replay or native action");
 const nz=R.declaration(rs["reference/nine_zero_transition"].body,"future_nine_zero_next_low_support");
 check("dedup_future_nine_Q_low_distinct",nz.groups.find(g=>g.name==="hql").type==="carry q i=1","Current frame has actual Q low0");
 const oldFrame=R.declaration(rs["reference/zero_nine_finite208"].body,"ZeroNineAlternatingFrame");
 check("dedup_208_frame_distinct",!eq(norm(R.parse(oldFrame.body)),norm(R.parse(R.declaration(source,"ZeroNineLow100Frame").body))),"Existing low010/R0 supplier is not silently reused");
 check("dedup_unknown_source_qualified",JSON.parse(rs["DEDUP_SCOPE.json"].body).bounded_prior_contracts.some(z=>z.module==="UniformNineEntry"&&z.defining_source===null),"No exhaustive absence claim from an unheld defining source");
 return {schema:"p196-source282-independent-current-comparisons-v1",reviewer:{logical_agent:"/root/uniform_gluing",actor:952},rows,total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,contracts:publicNames.map((name,i)=>({name,original_inputs:arities[i],literal_inputs:arities[i],full_result:true})),reached_definitions:[...reached].sort(),execution:{current_independent_checker:1,author_suite:0,old_suite:0,lean:0,native:0,provider:0,ref:0,workflow:0}};
}
