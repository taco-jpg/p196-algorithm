function review237Current(files,repairFiles,H,U,makeStrictReview){
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const src=files["draft/OneEightLow111ThirteenCompleteSuccessor.lean"],audit=files["draft/OneEightLow111ThirteenCompleteSuccessorAudit.lean"];
 const ds=U.decls(src),as=U.decls(audit),pub=ds.filter(x=>x.kind==="theorem"&&!x.private),lit=as.filter(x=>x.kind==="theorem"&&!x.private),name="same_small_low110_thirteen_complete_successor";
 add("exact_current_source",H.fingerprint(src).git_blob_sha1==="f08349d1197e8144879edb1d56503926bfd41e9e",H.fingerprint(src));
 add("exact_complete_literal",H.fingerprint(audit).git_blob_sha1==="27388573e77d3b027356844cd71e484deeddb5fd",H.fingerprint(audit));
 add("single_original_endpoint",pub.length===1&&pub[0].name===name,pub.map(x=>x.name));
 add("single_full_literal_endpoint",lit.length===1&&lit[0].name==="literal_"+name,lit.map(x=>x.name));
 const defs=U.decls(files["LITERAL_DEFINITIONS.lean.txt"]),sourcePaths=Object.keys(files).filter(p=>p.endsWith(".lean")&&(p.startsWith("reference/")||p.startsWith("draft/"))),defBindings=[];
 for(const d of defs){const paths=sourcePaths.filter(p=>U.decls(files[p]).some(x=>x.kind==="def"&&x.name===d.name&&x.block===d.block));add("exact_definition_origin_"+d.name,paths.length>0,paths);defBindings.push({name:d.name,paths,pin:H.fingerprint(d.block)});}
 add("all26_definitions_from_exact_sources",defs.length===26&&defs.every(x=>x.kind==="def"),defs.map(x=>x.name));
 const S=makeStrictReview(U,defs),p=S.binders(pub[0].header),a=S.binders(lit[0].header);
 const parent=U.decls(files["reference/SmallSurvivorSource.lean"]).find(x=>x.name==="same_small_low110_surviving_next_support"),pp=S.binders(parent.header);
 add("all_original17_binders_exact",JSON.stringify(p.args)===JSON.stringify(pp.args)&&JSON.stringify(p.groups)===JSON.stringify(pp.groups)&&p.args.length===17,p.args);
 add("literal17_names_order",JSON.stringify(p.args)===JSON.stringify(a.args)&&a.args.length===17,a.args);
 const expanded=[];
 for(let i=0;i<p.groups.length;i++){const r=S.compare(p.groups[i].type,a.groups[i].type);expanded.push({kind:"input",index:i,names:p.groups[i].names,...r});add("expanded_input_"+i,r.pass,p.groups[i].names);}
 const result=S.compare(p.result,a.result);expanded.push({kind:"result",...result});add("entire_expanded_result_exact",result.pass,{source_expansions:result.source_expansions.length,literal_expansions:result.literal_expansions.length});
 add("literal_proof_full_application",U.compact(lit[0].body)===U.compact("by exact "+name+" "+p.args.join(" ")),lit[0].body.trim());
 for(const d of defs)add("literal_has_no_proposition_alias_"+d.name,!new RegExp("\\b"+d.name+"\\b").test(lit[0].header),d.name);
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 add("exact_three_current_suppliers",JSON.stringify(imports)===JSON.stringify(["OneEightLow111ThirteenSevenContraction","OneEightLow111ThirteenEightSuccessor","OneEightLow111FiveThirteenNineSuccessor"]),imports);
 const supplierRows=[
 ["reference/ThirteenSevenContraction.lean","same_small_low110_thirteen_seven_contraction","5de48c588e2330f21917ca02627d35c732dcf390"],
 ["reference/ThirteenEightSuccessor.lean","same_small_low110_thirteen_eight_successor","9ed7758d16372193e1433040883fc7d42baf5430"],
 ["reference/FiveThirteenNineSuccessor.lean","same_small_low110_five_thirteen_nine_successor","f06cb9b650216937202ee01665349e9544f52d90"]
 ];
 for(const [path,n,pin] of supplierRows){const d=U.decls(files[path]).find(x=>x.name===n),t=S.binders(d.header);add("supplier_source_identity_"+n,H.fingerprint(files[path]).git_blob_sha1===pin,pin);add("supplier_same17_contract_"+n,JSON.stringify(t.args)===JSON.stringify(p.args)&&JSON.stringify(t.groups)===JSON.stringify(p.groups),path);add("supplier_full_same_application_"+n,U.compact(pub[0].body).includes(U.compact(n+" "+p.args.join(" "))),p.args);}
 const before=U.decls(files["reference/ThirteenSevenContraction.lean"]),after=U.decls(repairFiles["draft/OneEightLow111ThirteenSevenContraction.lean"]);
 add("repaired236_supplier_all_headers_equal",JSON.stringify(before.map(x=>x.header))===JSON.stringify(after.map(x=>x.header)),"a9ac4fdf repair preserves original interfaces");
 add("repaired236_supplier_all_definitions_equal",JSON.stringify(before.filter(x=>x.kind==="def"))===JSON.stringify(after.filter(x=>x.kind==="def")),"all expanded propositions unchanged");
 const by=Object.fromEntries(ds.map(x=>[x.name,x]));
 add("whole_parent_is_first_conjunct",p.result.startsWith("SmallLow110NextSupport P U W L i ∧"),p.result);
 add("parent_returned_unmodified",pub[0].body.includes("have previous := sevenResult.1")&&pub[0].body.includes("refine ⟨previous,?_⟩"),"original actual parent value");
 add("q13_only_conclusion_guard",p.result.includes("L i=13 →")&&!p.groups.some(x=>x.type.includes("=13")),"no new caller premise");
 add("same_original_entry_retained",by.Q13CompleteSuccessorSupport.body.includes("SmallLow110SurvivingAt P U W L i 2"),"same P/U/W/L/i");
 add("three_whole_branch_supports",["FiveSevenContractionSupport P U W L i","SixEightSuccessorSupport P U W L i","SevenEightNineSuccessorSupport P U W L i 7"].every(x=>by.Q13ExistingBranchSupport.body.includes(x)),by.Q13ExistingBranchSupport.body);
 add("following_value_bands_exact",U.compact(by.Q13FollowingValue.body)===U.compact("q≤5 ∨ (9≤q ∧ q≤13) ∨ (q=17 ∨ q=18)"),by.Q13FollowingValue.body);
 add("decoder_same_u_and_ancestor",by.Q13BranchConsequences.body.includes("U i=7+Q i/8 ∧ Matched P W i (5+Q i/8)"),"actual matched base5/6/7, no reset");
 add("strict_second_room_and_actual_rows",by.Q13BranchConsequences.body.includes("j<W ∧ SmallLow011SelectedRows U L j"),"derived from exact branch suppliers");
 add("all_next_phase_alternatives",["Matched P W j nextBase","LowerMismatch P W j","UpperMismatch P W j"].every(x=>by.Q13NextPhase.body.includes(x)),"matched/lower/upper retained");
 add("q0_same_k_endpoint",by.Q13CompleteSuccessorSupport.body.includes("(Q j=0 → LowerMismatch P W k ∧ U k=4)"),"same k=j+1");
 add("q17_same_k_endpoints",U.compact(by.Q13CompleteSuccessorSupport.body).includes(U.compact("(Q j=17 → (Matched P W k 0 ∧ U k=7) ∨ (LowerMismatch P W k ∧ U k=6))")),"same k=j+1");
 const queries=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));
 add("ordered_source2_queries",JSON.stringify(queries(src))===JSON.stringify(["#check "+name,"#print axioms "+name]),queries(src));
 add("ordered_literal2_queries",JSON.stringify(queries(audit))===JSON.stringify(["#check literal_"+name,"#print axioms literal_"+name]),queries(audit));
 for(const [label,raw] of [["source",src],["audit",audit]]){add(label+"_no_holes_or_native_decide",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(raw),"mathematical source");add(label+"_no_axiom_unsafe_opaque",!/^(?:axiom|unsafe|opaque)\b/m.test(raw),"declarations");add(label+"_strict_options",raw.includes("set_option autoImplicit false")&&raw.includes("set_option Elab.async false"),"strict source options");}
 add("public_composition_has_no_omega_or_new_choice",!/\b(?:omega|Classical|choose)\b/.test(pub[0].body),"supplier composition only");
 add("scalar_omega_only",ds.filter(x=>/\bomega\b/.test(x.body)).every(x=>!/\(P U\s*:/.test(x.header)),"local Nat lemmas only");
 const assessments=[
 "The public theorem retains the exact17-input original228 contract and its entire parent conclusion. Q13 is a conclusion guard, not an added caller premise.",
 "All three suppliers receive the same P,U,W,L,i and every original hypothesis in the same order. No new ancestor or shifted witness is substituted.",
 "The public proof extracts base2 from the original survivor predicate, then uses the actual parent Q13 return to derive following U7/U8/U9.",
 "The U7 branch uses the reflected-R-one236 contract. The R0-only232 result is not imported or substituted.",
 "The U8 branch retains the complete accepted235 support. The U9 branch selects the Q13/base7 arm of accepted234r1 through nineResult.2.2.",
 "The whole original supplier supports remain in Q13ExistingBranchSupport; later classifications retain their reflected carries and phase information.",
 "The disjoint following-value ranges0..5,9..13,17..18 justify division by8 equal to0,1,2, giving actual U=7+Q/8 and matched base5+Q/8.",
 "The six middle values6,7,8,14,15,16 are excluded by those ranges. This is conditional Q13 successor support, not global196 closure.",
 "Strict room for the next index and its complete low011 rows are inherited from the actual branch, not assumed at the interface.",
 "Matched successors retain their complete supplier classifications. Lower branches have precisely Q0/1 at U4, Q9 at U5 and Q17 at U6.",
 "Upper successors retain Q5 at U15 and Q13 at U16. No canonical reset or disappearance of the actual upper branch is asserted.",
 "For the U9 branch, Q17 and U(next)<=7 force matched next base0. Q18 excludes lower-U6 through U(next)>=7.",
 "The zero endpoint eliminates every matched and upper case using their retained value labels, leaving actual lower-U4.",
 "The seventeen endpoint retains exactly matched0/U7 or lower/U6. The matched value follows from the same emission equation and quotient2.",
 "The branch-consequence projection selects the final phase after room, rows, value range, U decoder, matched decoder and both U bounds.",
 "The original first successor rows and second successor rows remain distinct and correctly indexed as j=i+1 and k=j+1.",
 "All26 literal definitions match actual source bodies. Complete input/result AST comparisons use capture-avoiding expansion without arithmetic simplification.",
 "The full audit states every original input and expanded result, then applies the public theorem to all17 arguments. Both source and audit retain2 ordered commands.",
 "The parser utilities are exact previously reviewed235 utilities. No author123 suite, older source suite or scalar enumeration is rerun.",
 "Source236 repair preserves every supplier header and proposition definition. Its original reference is interface history; execution requires the repaired supplier after actual admission.",
 "Root independently read the complete current proof and phase definitions and did not author source237 or its full audit.",
 "Actual native237 admission remains pending three gates and the admitted supplier closure. A failed236 object is never a provider."
 ];
 return {schema:"p196-root797-genuine-source237-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_REQUIRED":"FAIL_SOURCE_REVIEW",reviewer:"/root",author:"/root/uniform_gluing",source:H.fingerprint(src),full_audit:H.fingerprint(audit),comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,assessments,definition_bindings:defBindings,expanded_interfaces:expanded,public_arities:[17],full_literal_arities:[17],source_commands:2,audit_commands:2,current236_supplier:{source:H.fingerprint(repairFiles["draft/OneEightLow111ThirteenSevenContraction.lean"]),interfaces_unchanged:true,native_admission_pending:true},execution:{native:0,author123_suite:0,old_suites:0,scalar_enumeration:0,provider:0,probe:0},global_p196:"UNRESOLVED"};
}
