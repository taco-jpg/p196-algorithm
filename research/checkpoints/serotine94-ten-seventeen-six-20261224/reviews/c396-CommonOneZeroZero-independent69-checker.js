function reviewCommon100(I,U){
  const checks=[],assessments=[];
  const check=(id,pass,details=null)=>{checks.push({id,pass:!!pass,details});if(!pass)throw Error("review finding: "+id);};
  const samePin=(a,b)=>a&&b&&(a.blob||a.git_blob)===(b.blob||b.git_blob)&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const norm=s=>s.replace(/\s+/g," ").trim();
  const header=(r,name)=>{const i=r.indexOf("theorem "+name+"\n");if(i<0)throw Error("header "+name);return r.slice(i,r.indexOf(":=",i)).trimEnd();};
  const inputs=h=>{let depth=0,start=-1,out=[];for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth===0)start=i+1;depth++;}else if(h[i]===")"){depth--;if(depth===0){const g=h.slice(start,i),c=g.indexOf(":");if(c>=0)out.push(...g.slice(0,c).trim().split(/\s+/));}}}return out;};
  for(const [k,b] of Object.entries(I))check("input-authentication-"+k,U.git(b.raw)===(b.pin.blob||b.pin.git_blob)&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256,b.pin);
  const H=JSON.parse(I.handoff.raw),A=JSON.parse(I.api.raw),C=JSON.parse(I.context.raw),G=JSON.parse(I.gate.raw),R=JSON.parse(I.authorRecord.raw),P=JSON.parse(I.correctedParentH.raw),s=I.source.raw,audit=I.audit.raw;
  check("selected-handoff-source-audit",samePin(H.source,I.source.pin)&&samePin(H.audit,I.audit.pin),null);
  check("handoff-api-and-context",samePin(H.artifacts.api,I.api.pin)&&samePin(H.artifacts.context,I.context.pin),null);
  for(const [k,b] of Object.entries(A.complete_sources))check("complete-owning-source-"+k,U.git(b.raw)===(b.pin.blob||b.pin.git_blob)&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256,b.pin);
  check("new-complete-bodies-match-standalone",A.complete_sources.source.raw===s&&A.complete_sources.audit.raw===audit,null);
  check("direct-imports-exact",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.COneNineCommonOlderHistory","import P196.Actual196TwoFourteenOuterOneZeroCorrelation"]),null);
  check("namespace-exact",s.includes("namespace Direct196Nongrowth.COneNineCommonOneZeroZero\n"),null);
  check("source-options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]),null);
  const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no-proof-bypass-or-limits-change",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean)&&!/maxHeartbeats|maxRecDepth|linter\.unusedVariables/.test(clean),null);
  const names=["actual_twelve_eighteen_residual_incoming","supplied_common_one_zero_zero"];
  check("public-theorem-set",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names),null);
  const examples=audit.match(/example[\s\S]*?(?=\n\nexample|\n\n#print|$)/g)||[];
  check("complete-four-audit-examples",examples.length===4,null);
  for(let i=0;i<2;i++){
    const n=names[i],h=header(s,n),entry=A.interfaces.find(x=>x.name===n),example=examples[i],eh=example.slice(0,example.indexOf(":="));
    check("public-header-api-"+n,entry&&norm(entry.header)===norm(h),entry?.inputs);
    check("complete-input-count-"+n,inputs(h).length===(i===0?10:7),inputs(h));
    check("full-imported-audit-type-"+n,norm(eh)===norm(h.replace("theorem "+n,"example")),null);
    check("full-ordered-application-"+n,norm(example.slice(example.indexOf(":=")+2))===norm(entry.ordered_application),entry.ordered_application);
  }
  check("predicate-audit-arities",inputs(examples[2].slice(0,examples[2].indexOf(":="))).length===5&&inputs(examples[3].slice(0,examples[3].indexOf(":="))).length===6,A.predicate_inputs);
  check("qualified-ordered-axiom-queries",JSON.stringify(audit.match(/^#print axioms .+$/gm))===JSON.stringify(names.map(n=>"#print axioms Direct196Nongrowth.COneNineCommonOneZeroZero."+n)),null);
  const copied=["bit_cases","reflected_cell","ng_balance","growing_head","ng_head_inverse","le_of_seven","lt_of_six","previous_width_six","bit_one_of_nonzero"];
  check("copied-helper-inventory",JSON.stringify(A.literal_private_copies.map(x=>x.name))===JSON.stringify(copied),null);
  for(const c of A.literal_private_copies)check("literal-inherited-helper-"+c.name,c.original===c.selected&&s.includes(c.selected)&&A.complete_sources.Common.raw.includes(c.original)&&samePin(c.original_owner,A.complete_sources.Common.pin),{credit:"LITERAL_COPY_ONLY; NO_NEW_DONOR_PROOF_REVIEW"});
  const body=A.complete_stored_Common_body;
  check("whole-stored-common-body-literal",typeof body==="string"&&s.includes(body)&&A.complete_sources.Common.raw.includes(body),{bytes:U.bytes(body),sha256:U.sha256(body)});
  check("old-whole-common-carrier-retained",s.includes("  CommonOlderData t LF a b h f ∧\n  ∃ (g p q : Nat → Nat)"),null);
  check("same-original-stored-witness-extraction",s.includes("obtain ⟨g,p,q,LG,LP,LQ,A,B,C,stored⟩ := data.2.2.2.2.2.2.2.2")&&s.includes("refine ⟨data,g,p,q,LG,LP,LQ,A,B,C,complete,?_⟩"),null);
  check("only-one-new-actual-predecessor",(s.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1&&s.includes("previous_columns t L d age canD"),null);
  check("actual-age-before-choice",s.indexOf("have age := actual_width_four_positive")<s.indexOf("obtain ⟨e,K,canE,nextR,mapR⟩"),null);
  const ownerNames=["actual_six_nine_three_high_impossible","actual_six_nine_eight_small_impossible"];
  for(let i=0;i<2;i++){
    const n=ownerNames[i],entry=A.called_original_owners[i],h=header(A.complete_sources.CP152OneZero.raw,n);
    check("accepted-owner-full-type-"+n,norm(entry.header)===norm(h)&&inputs(h).length===8&&samePin(entry.source,A.complete_sources.CP152OneZero.pin),h);
    check("same-actual-owner-application-"+n,i===0?s.includes("(t-1) K (R 3) e fitFive highFourth canE front"):s.includes("(t-1) K 1 e fitFive (by decide) canE front"),null);
  }
  check("no-widened-correlation-application",!s.includes("Actual196TwoFourteenOuterOneZero.actual_twelve_eighteen_bit_correlation"),null);
  check("selected-existing-gate-source-object",samePin(G.source,A.complete_sources.CP152OneZero.pin)&&samePin(G.object,H.existing_supplier.object)&&samePin(R.native.source,G.source)&&samePin(R.native.object,G.object),null);
  const stages=[G.reused_strict,...G.stages];
  check("existing-three-stage-metadata-only",G.status==="PASSED"&&stages.length===3&&stages.every(x=>x.status==="passed"&&x.exit_code===0&&!x.wall_timeout),stages.map(x=>({name:x.name,elapsed_seconds:x.elapsed_seconds,log_pin:x.log_pin})));
  check("original-parent-and-same-object-conservation",G.input_objects_unchanged===true&&G.same_object_unchanged===true&&R.native.all_parent_objects_unchanged===true,null);
  for(const n of ownerNames){const q="Actual196TwoFourteenOuterOneZero."+n;check("existing-imported-axioms-"+n,JSON.stringify(G.imported_axioms[q])===JSON.stringify(["propext","Classical.choice","Quot.sound"]),{qualified:q,axioms:G.imported_axioms[q],modern_full_type_credit:false});}
  check("historical-custody-qualifications",G.limits.wall_seconds===1210&&R.boundaries.independent_peer==="PENDING"&&R.boundaries.canonical_adoption==="ROOT_SEPARATE"&&H.existing_supplier.scope_qualification.includes("no modern full-type"),null);
  for(const m of ["P196.Direct196Nongrowth.COneNineCommonOneZeroZero","P196.Actual196TwoFourteenOuterOneZeroCorrelation"]){
    const row=C.nodes.find(x=>x.module===m);
    check("bounded-context-row-join-"+m,row&&samePin(row.source,m.includes("CommonOneZeroZero")?I.source.pin:G.source)&&row.complete_source_raw===(m.includes("CommonOneZeroZero")?s:A.complete_sources.CP152OneZero.raw),{whole127_context_review:false});
  }
  const oldParent=A.complete_sources.Common.raw,start=oldParent.indexOf("def CommonOlderData\n"),end=oldParent.indexOf("\nprivate theorem ng_head_inverse",start),strong=oldParent.slice(start,end);
  check("corrected-parent-conditional-type-literal",I.correctedParent.raw.includes(strong)&&samePin(P.source,I.correctedParent.pin),{parent_authored_by_reviewer:true,parent_independent_credit:false});
  check("child-does-not-call-retired-producer",!s.includes("actual_common_older_history"),null);
  check("parent-failure-explicit",I.parentDiagnostic.raw.includes("omega could not prove")&&I.parentCounterexample.raw.includes("q_third_closed_counterexample"),{historical_context_parent:"27e0 failed; frozen127 is historical",replacement_parent:I.correctedParent.pin,actual_unconditional_conclusion:false});
  const assess=(id,statement)=>assessments.push({id,verdict:"PASS_SOURCE_REASONING_ONLY",statement});
  assess("growing-mode","The SAME predecessor from previous_columns is admissible; head12 excludes its growing mode because a decimal residue plus1 is at most10. The edge directions are reversed exactly from the owning previous_columns conclusion.");
  assess("age-width","Positive age is derived from the supplied canonical row and fit7 before the sole predecessor choice. nextWidth gives predecessor width at least6; nongrowth then gives K=L and fit7 without a caller age premise.");
  assess("first-two-cells","The reflected and ordinary balances at indices0/1 give R0=6,R1=9, low1=low2=far1=far2=0. Every coefficient belongs to the one selected e, with independent reflected indices.");
  assess("third-scalar","For B0 the high quotient forces X<10 and the emission gives X3,H1,A0. For B1 it gives X8,H0,A0. Thus X=3+5B and far3=1-B exactly.");
  assess("fourth-scalar","The four B/C cases give (X,A,H)=(11,1,0),(15,1,1),(1,0,0),(5,0,1). These are precisely X=10*(1-B)+1+4C, low4=1-B and far4=C.");
  assess("B-zero-exclusion","B0 yields the SAME canonical row [6,9,3,11+4C] at t-1 and widthK>=5. The original high-fourth endpoint requires only fourth>=11 and is applied with these exact premises.");
  assess("C-zero-exclusion","After B1, C0 yields the SAME row [6,9,8,1]. The existing small-fourth endpoint accepts1<=3 and the retained canonical row/width; no fourth1+9c correlation theorem is widened.");
  assess("width-eight","The selected predecessor is [6,9,8,5]. At K7, its index3 is the reflected center and admissibility requires even parity, contradicting5. Hence K=L>=8.");
  assess("generic-result","The result retains the sole e/K, canonical time t-1, exact width equality, admissibility, the physical edge, nongrowth and every stated low/far1-4 port. It does not claim a stronger generic conclusion about unspecified suffixes.");
  assess("supplied-history","The full old CommonOlderData stays first; its entire stored g/p/q body is copied literally. Under the internal100 guard, A1 follows from a<=A, and the generic result is applied at t-3 to the stored q. No replacement g/p/q is chosen.");
  assess("outer-width","The generic eight<=LQ is incoming.2.2.1; widthQ:LQ+1=LF transports its successor bound to9<=LF. The original caller remains seven inputs with no added age or width premise.");
  assess("conditional-scope-after-parent-correction","This child only consumes the literal stronger CommonOlderData as a premise. Its validity does not prove that the retired unconditional Common producer exists. The corrected parent preserves that conditional type; the actual C=1 missing branch remains outside this child.");
  return {
    schema:"R94_C396_COMMON100_GENUINE_SOURCE_API_REVIEW_V1",reviewer:"proof_inventory",
    status:"PASS_SOURCE_API_ONLY_NATIVE_PENDING",genuine_independent_new_source_review:true,
    check_count:checks.length,checks,mathematical_assessment_count:assessments.length,mathematical_assessments:assessments,
    source:I.source.pin,audit:I.audit.pin,reviewed_handoff:I.handoff.pin,reviewed_api:I.api.pin,
    input_pins:Object.fromEntries(Object.entries(I).map(([k,v])=>[k,v.pin])),
    attribution:{reviewer_authored_Common_parent:true,nine_literal_helpers_inherited:true,copied_parent_proof_independent_credit:false,CP152_proof_replay:false,CommonR2_reviewer_authored:true,CommonR2_independent_review_not_claimed:true},
    qualifications:{whole127_context_review:false,current_runtime_provider_review:false,frozen127_parent:"Historical failed27e0 preserved; no runtime admission is inferred.",historical_CP152_wall_seconds:1210,historical_CP152_independent_peer:"PENDING",historical_CP152_canonical_adoption:"ROOT_SEPARATE",modern_full_type_native_upgrade:false,unconditional_Common_or_global196_claim:false},
    findings:[],subject_corrections:[],
    execution:{lean:false,official_checker:false,accepted_proof_replay:false,old_review_program_replay:false,object_payload_read:false,original_log_endpoint_read:false,ref_mutation:false}
  };
}