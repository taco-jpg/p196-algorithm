function review240WrapperRefinement(F,H){
 const records=[],check=(id,pass,details={})=>records.push({id,pass:!!pass,...details}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=F["reference/ORIGINAL_SOURCE240.lean"],current=F["candidate/OneEightLow111FourMiddleSuccessor.lean"],audit=F["candidate/OneEightLow111FourMiddleSuccessorAudit.lean"],d=JSON.parse(F["candidate/EXACT_WRAPPER_REFINEMENT.json"]);
 check("old_whole_pin",eq(H.fingerprint(old),d.before)&&d.before.git_blob_sha1==="340168fc9c8aadef9aaf96da9d0f8557f80c02dc");
 check("current_whole_pin",eq(H.fingerprint(current),d.after)&&d.after.git_blob_sha1==="8bc1ea9df234dd34f460f7bfb9fd663ff0742e15");
 check("full_audit_whole_pin",eq(H.fingerprint(audit),d.full_audit)&&d.full_audit.git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825"&&d.full_audit.bytes===21624);
 check("delta245",H.fingerprint(current).bytes-H.fingerprint(old).bytes===245);
 check("two_exact_groups",d.groups.length===2);
 let forward=old;for(const g of d.groups){check("forward_span/"+g.id,forward.split(g.before).length-1===1&&g.occurrences===1);forward=forward.replace(g.before,g.after);}
 check("whole_forward",forward===current);
 let inverse=current;for(const g of [...d.groups].reverse()){check("inverse_span/"+g.id,inverse.split(g.after).length-1===1);inverse=inverse.replace(g.after,g.before);}
 check("whole_inverse",inverse===old);
 const declarations=raw=>{
  const ms=[...raw.matchAll(/^(private theorem|theorem|def) ([A-Za-z0-9_]+)/gm)],out={};
  for(let n=0;n<ms.length;n++){const m=ms[n],end=n+1<ms.length?ms[n+1].index:raw.indexOf("\n#check ",m.index),text=raw.slice(m.index,end<0?raw.length:end),cut=text.indexOf(":=");if(cut<0)throw Error("Header terminator "+m[2]);out[m[2]]={kind:m[1],header:text.slice(0,cut+2),body:text.slice(cut+2),text};}
  return out;
 };
 const a=declarations(old),b=declarations(current),names=Object.keys(a);
 check("old18_current19",names.length===18&&Object.keys(b).length===19);
 check("one_new_private_helper",eq(Object.keys(b).filter(n=>!Object.hasOwn(a,n)),["four_middle_wrapper_selection"])&&b.four_middle_wrapper_selection.kind==="private theorem");
 for(const name of names){check("retained_header/"+name,a[name].header===b[name].header);if(name!=="same_small_low110_four_middle_reduction")check("retained_body/"+name,a[name].body===b[name].body);}
 const expectedHeader=`private theorem four_middle_wrapper_selection
    (base returnedBase u : Nat) (baseOne : base=1)
    (emission : u=base+returnedBase) (middle : u=5 ∨ u=6) :
    (returnedBase=4 ∨ returnedBase=5) ∧ u=returnedBase+1 :=`;
 check("new_helper_exact_Nat_telescope",b.four_middle_wrapper_selection.header===expectedHeader);
 check("new_helper_exact_omega_body",b.four_middle_wrapper_selection.body.trim()==="by\n  omega");
 check("new_helper_no_dependent_context",!/\b(?:P|U|W|L|i|j|carry|nextColumns|Exists|choose)\b/.test(b.four_middle_wrapper_selection.text));
 check("new_helper_unique_name",current.split("private theorem four_middle_wrapper_selection").length===2);
 const wrapper=b.same_small_low110_four_middle_reduction.body;
 check("caller_baseOne_retained",wrapper.includes("have baseOne : base=1 := by\n    dsimp only [SmallLow110Survivor] at survivors\n    omega"));
 check("caller_middle_alias_retained",wrapper.includes("change U j=5 ∨ U j=6 at middleValue"));
 check("caller_emission_alias_retained",wrapper.includes("change U j=base+returnedBase at emission"));
 check("caller_exact_six_positional_arguments",wrapper.includes("four_middle_wrapper_selection base returnedBase (U j) baseOne emission middleValue"));
 check("caller_same_existential_witness",wrapper.includes("obtain ⟨returnedBase,_lower,_upper,nextMatched,emission⟩ := q4 qFour")&&wrapper.includes("exact ⟨returnedBase,selectedBase,"));
 check("caller_whole_parent_retained",wrapper.includes("refine ⟨previous,?_⟩")&&wrapper.includes("have retained := previous"));
 check("caller_same_inlet_fields",wrapper.includes("have inlet : FourMiddleLow011Entry P U W L j returnedBase :=\n    ⟨room,selectedBase,nextMatched,selectedValue,nextLowU,nextLowT,nextLowR⟩"));
 check("caller_same_generic_application",wrapper.includes("same_four_middle_low011_support P U W L j returnedBase\n      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet"));
 const queries=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)),imports=s=>s.split("\n").filter(x=>/^import /.test(x)),options=s=>s.split("\n").filter(x=>/^set_option /.test(x));
 check("source_all_four_queries_unchanged",queries(current).length===4&&eq(queries(old),queries(current)));
 check("audit_four_queries_retained",queries(audit).length===4);
 check("sole228_import_unchanged",eq(imports(old),imports(current))&&eq(imports(current),["import OneEightLow111SmallSurvivorSuccessor"]));
 check("all_options_unchanged",eq(options(old),options(current)));
 check("no_new_axiom_sorry_linter_disable",!/\b(?:sorry|admit|axiom)\b/.test(current)&&!current.includes("linter.unusedVariables false"));
 const peer=JSON.parse(F["reference/PRIOR_AUDIT205_REVIEW.json"]);
 check("prior_genuine_peer_whole",H.fingerprint(F["reference/PRIOR_AUDIT205_REVIEW.json"]).git_blob_sha1==="223b4ca84ff0630f10cc5031952c532fe0f76d2e");
 check("prior205_18_current_baseline",peer.comparisons.total===205&&peer.assessments.total===18&&peer.candidate_changes===0);
 check("delta_preserves_pending_status",d.status==="UNCOMPILED_SOURCE_ONLY_REVIEW_REQUIRED"&&d.native_executions===0&&d.new_mathematical_hypotheses===0);
 check("no_observed240_failure_claim",d.motivation.includes("without claiming an observed240 failure"));
 return{schema:"p196-source240-wrapper-refinement-independent-comparisons-v1",records,total:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass),old205_suite:0,author9_suite:0,native:0,candidate_changes:0};
}
