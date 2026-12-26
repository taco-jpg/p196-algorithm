function independentlyCheckFourEdgePackage(I, gitBlob) {
 const out=[],check=(name,p,evidence=null)=>{out.push({name,pass:!!p,evidence});if(!p)throw new Error("four-edge peer: "+name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,x)=>s.split(x).length-1;
 const F=I.files,G=F.generic_source,N=F.numeric_source,A=JSON.parse(F.api),T=JSON.parse(F.full_types),D=JSON.parse(I.inverse);
 check("six_actual_source_API_audit_identities",Object.keys(F).length===6&&Object.entries(F).every(([k,v])=>gitBlob(v)===I.pins[k]));
 check("Foundation_f04e_and_helper_provenance",gitBlob(I.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&gitBlob(I.f04e)==="f04e9e2f4765d95b7999527cb6730768a964c6d7"&&gitBlob(I.f3ff)==="f3ffcd12f2ee68bd88bb64eb96cdd6c20bc2d5a6");
 const inverse=[];
 for(const f of D.files){
  const target=F[f.key],stage=f.stages[0];
  const pass=f.before===""&&f.after===target&&f.stages.length===1&&stage.position===0&&stage.from===""&&stage.to===target&&f.before_git_blob===gitBlob("")&&f.after_git_blob===gitBlob(target);
  if(!pass)throw new Error("creation inverse "+f.key);
  inverse.push({key:f.key,forward:true,inverse:true,source:f.after_git_blob});
 }
 check("six_whole_forward_inverse_creations",inverse.length===6,inverse);
 function binders(s){let d=0,start=0;const result=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(d++===0)start=i+1;}else if(s[i]===")"&&--d===0){const group=s.slice(start,i),j=group.indexOf(":");if(j>0){const left=group.slice(0,j).trim();if(/^[a-zA-Z][a-zA-Z0-9_]*(\s+[a-zA-Z][a-zA-Z0-9_]*)*$/.test(left))result.push(...left.split(/\s+/));}}}return result;}
 check("three_independently_counted_full_headers",T.endpoints.length===3&&eq(T.endpoints.map(p=>binders(p.header).length),[23,10,10])&&T.endpoints.every(p=>eq(binders(p.header),p.args)),T.endpoints.map(p=>({name:p.name,args:binders(p.header)})));
 check("literal_source_and_imported_boundaries",T.endpoints.every(p=>count(F[p.file+"_source"],p.header+" := by")===1&&count(F[p.file+"_audit"],p.header.replace("theorem "+p.name,"example")+" := by")===1));
 check("fully_applied_unspecialized_audit_terms",T.endpoints.every(p=>count(F[p.file+"_audit"],"exact "+p.fully_qualified+" "+p.args.join(" "))===1));
 check("all_source_and_imported_axiom_prints",T.endpoints.every(p=>count(F[p.file+"_source"],"#print axioms "+p.name+"\n")===1&&count(F[p.file+"_audit"],"#print axioms "+p.fully_qualified+"\n")===1));
 check("six_predicate_definitions_exact_in_API_and_source",Object.keys(T.supporting_predicate_definitions).length===6&&eq(T.supporting_predicate_definitions,A.supporting_predicate_definitions)&&Object.entries(T.supporting_predicate_definitions).every(([k,v])=>count(k==="CanonicalFourIncoming"?N:G,v)===1));
 check("only_two_direct_import_edges",eq(G.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes"])&&eq(N.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn"]));
 check("ordinary_Lean_no_unverified_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro|by_contra)\b/.test(G+N)&&!G.includes("congrArg2")&&!N.includes("congrArg2"));
 check("explicit_deterministic_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"].every(x=>G.includes(x)&&N.includes(x)));
 const start=I.f3ff.indexOf("private theorem canonical_step_pair_predecessor"),end=I.f3ff.indexOf("\ntheorem two_reverse_add_ten_five_nine_eighteen_impossible",start),helper=I.f3ff.slice(start,end);
 check("canonical_helper_byte_identical",gitBlob(helper)==="be6c29d40d38af24ab2f91a806cd079f44372afc"&&count(N,helper)===1);
 check("three_complete_physical_input_joins_and_actual_output",T.endpoints[0].header.includes("(hvc : ∀ i, i < C → nextColumns v V i = c i)")&&T.endpoints[0].header.includes("(hcb : ∀ i, i < B → nextColumns c C i = b i)")&&T.endpoints[0].header.includes("(hba : ∀ i, i < A → nextColumns b B i = a i)")&&T.endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)"));
 check("no_input_clock_selected",!T.endpoints[0].header.includes("carry "));
 check("both_width3_cases_use_actual_symmetry",count(G,"growing_width_three_mirror q L hL3 hG")===2&&G.includes("columnSum_symmetric (extended q L) (L+1) 0"));
 check("four_actual_canonical_ancestors_and_four_joins",count(N,"    canonical_step_pair_predecessor ")===4&&count(T.supporting_predicate_definitions.CanonicalFourIncoming,"∀ i, i <")===4&&["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"].every(x=>N.includes(x)));
 check("exact_actual_orbit_clock_transport",T.endpoints[2].header.includes("(hk : 4 ≤ k)")&&N.includes("have hage : k-4+4 = k := by omega")&&N.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
 check("API_declares_necessity_without_witness_or_exclusion",A.mathematical_scope.no_unconditional_exclusion&&A.mathematical_scope.no_constructed_full_history_control&&A.mathematical_scope.no_actual196_occurrence_claim&&A.mathematical_scope.no_fixed_reflected_cut_for_outer10);
 return {schema:"p196-four-edge-independent-static-v1",status:"PASS_SOURCE_ONLY",checks:out.length,results:out,scope:"No new arithmetic enumeration, Lean invocation, accepted proof replay, provider acquisition or ref change."};
}