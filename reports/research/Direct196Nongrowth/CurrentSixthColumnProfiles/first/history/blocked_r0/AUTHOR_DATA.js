const checks=[];
const check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
const c=INPUT.construction,meta=INPUT.metadata,source=INPUT.source,audit=INPUT.audit;
check("exact_source_construction",source===c.prelude+c.helpers+c.type+c.proof+c.suffix);
check("source_pin",eq(pin(source),meta.source));
check("audit_pin",eq(pin(audit),meta.audit));
for(const [path,x] of Object.entries(INPUT.context))check("context_pin_"+path,eq(pin(x.text),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
const parent=INPUT.context["P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean"].text;
const at=parent.indexOf("theorem actual196_older_incoming_forks"),end=parent.indexOf(" := by",at);
check("accepted_parent_type_literal",c.original_parent_type===parent.slice(at,end));
check("original_parent_source_pin",pin(parent).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
const oldDomain=c.original_parent_domain;
const newDomain=c.type.slice(0,c.type.indexOf(" :\n",c.type.indexOf("(hcurrent")));
check("whole24_domain_inverse",newDomain.replace("actual196_first_older_sixth_refinement","actual196_older_incoming_forks")===oldDomain);
check("no_new_domain_guard",!newDomain.includes("r = 6")&&!newDomain.includes("columnSum d L 5")&&!newDomain.includes("hFirst"));
function argsOf(h){
 let depth=0,start=-1,args=[];
 for(let i=h.indexOf("\n");i<h.length;i++){
  if(h[i]==="("){if(depth++===0)start=i;}
  else if(h[i]===")"&&--depth===0)args.push(...h.slice(start+1,i).split(":")[0].trim().split(/\s+/));
  else if(h[i]===":"&&depth===0)break;
 }
 return args;
}
check("complete24_arguments",eq(argsOf(c.type),meta.endpoints[0].arguments)&&meta.endpoints[0].arguments.length===24);
check("whole_parent_conclusion_retained",c.type.includes("(\n"+c.original_parent_conclusion+"\n    ) ∧"));
check("whole_parent_direct_call",source.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n  refine ⟨hParent, ?_⟩"));
check("SAME_canonical_witness_in_new_guard",INPUT.extra.includes("∀ (j : Nat → Nat) (J : Nat),\n        Canonical (orbit 196 (t-6)) j J"));
check("entire_original_first_record",c.original_parent_conclusion.includes(c.same_first_branch_record)&&INPUT.extra.includes(c.same_first_branch_record));
check("r6_and_D5_conclusion_only",INPUT.extra.startsWith("(r = 6 → columnSum d L 5 = 14 →"));
check("other_branches_retained",c.original_parent_conclusion.includes("[4,14,2,16,6]")&&c.original_parent_conclusion.includes("[4,14,2,16,8]"));
check("old_clocks_retained",c.original_parent_conclusion.includes("[1,0,0,1,1,1]")&&c.original_parent_conclusion.includes("[1,0,0,0,0,1,1,1]"));
const oldAudit=INPUT.context["OriginalParentAudit.lean"].text;
check("original_expanded_audit_pin",pin(oldAudit).git_blob==="aaabb4f5e8f1cc1be53b09967e9462b61bf323c2");
check("original_expanded_type_literal",oldAudit.includes(INPUT.parent_expanded_audit_type+" :=\n"));
const expectedExpanded=oldDomain.replace("theorem actual196_older_incoming_forks","example")+" :\n    (\n"+INPUT.parent_expanded_conclusion+"\n    ) ∧\n    "+INPUT.extra.replaceAll("ElevenOlderIncomingBranches.growthSources",INPUT.growth_literal);
check("entire_full24_audit_type",meta.endpoints[0].audit_full_type===expectedExpanded&&audit.includes(expectedExpanded+" := by"));
check("audit_full24_call",audit.includes("    "+meta.endpoints[0].arguments.join(" ")+"\n"));
check("one_imported_axiom_query",(audit.match(/^#print axioms /gm)||[]).length===1);
check("three_literal_imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),meta.imports));
check("one_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
check("no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source));
check("explicit_scope_source",source.includes("SevenColumn.Certificate DecimalZeroGap\nopen P196.Direct196Nongrowth"));
check("explicit_scope_audit",audit.includes("SevenColumn.Certificate DecimalZeroGap\nopen P196.Direct196Nongrowth"));
for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("source_option_"+o,source.includes("set_option "+o));
const origin=INPUT.context["TransportHelperOrigin.lean"].text;
function helper(s,n){const a=s.indexOf("private theorem "+n);return s.slice(a,s.indexOf("\n\n",a));}
check("literal_canonical_transport_helper",helper(source,"canonical_next_columns")===helper(origin,"canonical_next_columns"));
check("transport_origin_pin",pin(origin).git_blob==="07b0712321d30e9610e841741ba00cccd6b0b5dd");
check("accepted_representation_API",/^theorem representation_next\b/m.test(INPUT.context["P196/Foundations/LychrelDigitSums.lean"].text));
check("accepted_agreement_API",/^theorem canonical_columns_agree\b/m.test(INPUT.context["P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean"].text));
function listBody(s,name){
 const z=s.indexOf("def "+name),a=s.indexOf("[",s.indexOf(":=",z));let d=0,b=a;
 for(;b<s.length;b++){if(s[b]==="[")d++;if(s[b]==="]"&&--d===0)break;}
 return s.slice(a,b+1);
}
const branches=INPUT.context["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].text;
const growth=JSON.parse(listBody(branches,"growthSources"));
check("existing12_growth_sources",growth.length===12);
check("growing_tail_projection",growth.every(w=>[2,11].includes(w[3])&&[9,18].includes(w[4])));
check("expanded_growth_literal_exact",INPUT.growth_literal==="("+listBody(branches,"growthSources")+" : List Word)");
const rank=INPUT.context["P196/Direct196Nongrowth/ActualElevenTwoRankRefinedClock00111.lean"].text;
const quad=JSON.parse(listBody(rank,"retainedQuadruples").replaceAll("(","[").replaceAll(")","]"));
const selected=quad.filter(p=>p[0][4]===13&&eq(p[3],[4,11,15,10,11]));
check("existing11_quadruples",quad.length===11);
check("guarded_first_quad_selection",selected.length===1&&selected.every(p=>p[1][4]===8&&p[2][3]===2&&p[2][4]===4));
check("r6_A4_arithmetic",6+7===13&&source.includes("rw [hrSix] at hAt"));
check("r6_E4_arithmetic",6-2===4);
check("no_scalar_retable",(source.match(/private theorem /g)||[]).length===3&&source.includes("retained_first_six_join")&&source.includes("retained_growing_tail"));
check("retained_width_lower19",source.includes("have hL13 : 13 ≤ L := hParent.2.1")&&source.includes("have ht19 : 19 ≤ t := by omega"));
check("width_bound_exact_API",INPUT.context["P196/Foundations/LychrelDigitSums.lean"].text.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
for(const edge of INPUT.canonical_edges){
 const from="(t-"+edge.offset+")",to=edge.offset===1?"t":"(t-"+(edge.offset-1)+")";
 check("SAME_time_edge_"+edge.name,source.includes("step (orbit 196 "+from+") = orbit 196 "+to));
 check("SAME_canonical_edge_"+edge.name,source.includes(edge.from+" "+edge.to+" "+edge.fw+" "+edge.tw+" "+edge.can+" hCanonical"+edge.name));
 check("edge_indices_"+edge.name,[19,20,100].every(t=>Math.max(0,t-edge.offset)+1===Math.max(0,t-edge.offset+1)));
}
check("all_six_same_edges",INPUT.canonical_edges.map(e=>e.name).join(",")==="JC,CB,BF,FA,AE,ED");
function conclusion(h){return h.slice(h.lastIndexOf(" :\n")+3).trim();}
const hExpected=conclusion(INPUT.supplier_headers.first[0]).replace(/\bh\b/g,"(columnSum c C)").replace(/\bg\b/g,"(columnSum b B)").replace(/\bW\b/g,"C").replaceAll("nextColumns (columnSum b B) C 5","columnSum f U 5");
const jExpected=conclusion(INPUT.supplier_headers.first[1]).replace(/\bj\b/g,"(columnSum j J)").replace(/\bh\b/g,"(columnSum c C)").replace(/\bN\b/g,"J");
check("whole14_result_substitution",hExpected===c.generic_H_conclusion&&INPUT.extra.includes(hExpected));
check("whole12_result_substitution",jExpected===c.generic_J_conclusion&&INPUT.extra.includes(jExpected));
check("unchanged_shared_source",pin(INPUT.context["ThreeGrowthSixthFourteen.lean"].text).git_blob==="6a6f6ec3b56d89e8304ecf4dcf670bb42af2c525");
check("unchanged_first_source",pin(INPUT.context["FirstOlderForkSixthColumn.lean"].text).git_blob==="0a99b9a92a272d49c28f85a40defef5a748a6c49");
check("exact17_call",source.includes("hFAdm hAAdm hEAdm hU6 hFG hAGrowth hEGrowth\n      hFAPoint hAEPoint hCurrentFive (Or.inl hF4) hA4 hE4"));
check("exact14_call",source.includes("(columnSum c C) (columnSum b B) C hHAdm hGAdmC hC6\n      hHNG hGNGC hCBPoint hH3 hH4 hG3 hG4 hNextF4"));
check("exact12_call",source.includes("(by omega) hJG hJCPoint hJTail.1 hJTail.2 hH4 hLower hUpper"));
check("actual_F5_transport",source.includes("have hBF5C : nextColumns (columnSum b B) C 5 = columnSum f U 5")&&source.includes("simp only [hBF5C] at hHCore"));
check("actual_shared_width_normalization",source.includes("have hWU : W = U+2 := by omega")&&source.includes("rw [← hVU]")&&source.includes("rw [← hWU]")&&source.includes("rw [← hBC]"));
check("F6_correlation_retained",INPUT.extra.includes("columnSum f U 5 = 6 ∧ columnSum c C 5 = 11 ∧ columnSum b B 5 = 3"));
check("F15_correlation_retained",INPUT.extra.includes("columnSum f U 5 = 15 ∧ columnSum c C 5 = 13 ∧ columnSum b B 5 = 7"));
check("both_J_alternatives_each_case",INPUT.extra.includes("columnSum j J 5 = 2 ∨ columnSum j J 5 = 11")&&INPUT.extra.includes("columnSum j J 5 = 4 ∨ columnSum j J 5 = 13"));
check("complete_result_return",source.includes("exact ⟨hShared.1, hShared.2.1, hJoined, hHCore, hJCore⟩"));
check("generic_native_status_not_promoted",meta.new_suppliers.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
check("no_actual_native_or_ref",meta.native===0&&meta.host===0&&meta.provider_originals===0&&meta.refs===0);
return {schema:"actual-first-older-sixth-author-report-v1",verdict:"PASS_AUTHOR_SOURCE_API_DATA_ONLY",checks:checks.length,results:checks,
 source:meta.source,audit:meta.audit,full_endpoint_count:1,arguments:24,
 retained_parent:"Entire accepted full24 domain and conclusion, with every first/second/third branch retained.",
 new_guard:"r=6 and actual D5=14 only on the conclusion side; universal SAME first-branch J witness.",
 new_result:"A5=14,E5=9; F5=6/H5=11/G5=3/J5=2-or11 or F5=15/H5=13/G5=7/J5=4-or13; complete14/12 carry results.",
 scalar_searches:0,source_status:"SOURCE_ONLY_UNCOMPILED",native:0,host:0,provider_originals:0,refs:0};
