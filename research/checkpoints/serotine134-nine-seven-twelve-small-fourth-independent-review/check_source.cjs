"use strict";
function checkSource(I,H){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass});
 const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=id=>{if(typeof I.bodies[id]!=="string")throw Error("Missing complete text "+id);return I.bodies[id];};
 const J=id=>JSON.parse(get(id)),R=id=>I.references.find(x=>x.id===id);
 const pinok=(t,p)=>["bytes","sha256","git_blob"].every(k=>H(t)[k]===p[k]);
 function declarations(s){const re=/^(?:private\s+)?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm,ms=[...s.matchAll(re)],out={};for(let i=0;i<ms.length;i++){out[ms[i][1]]=s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length).split(/\nend P196\./)[0].split(/\n\/--/)[0].trimEnd();}return out;}
 function rawType(s,name){const p=s.indexOf("theorem "+name);if(p<0)throw Error("Missing theorem "+name);const begin=p+("theorem "+name).length,end=s.indexOf(":= by",begin);if(end<begin)throw Error("Missing proof boundary");return s.slice(begin,end);}
 const cfg=I.config,src=get("current-source"),audit=get("current-audit"),api=J("current-api"),binding=J("current-binding"),deps=J("current-dependencies"),decl=declarations(src);
 for(const r of I.references){add("whole_pin:"+r.id,pinok(get(r.id),r));add("complete_immutable_ref:"+r.id,r.complete===true&&/^[a-f0-9]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));}
 add("25_complete_references",I.references.length===25);
 add("source_git_commit",I.metadata.source_commit.sha===cfg.core&&I.metadata.source_commit.tree.sha===binding.source_tree);
 add("binding_git_commit",I.metadata.binding_commit.sha===cfg.binding&&eq(I.metadata.binding_commit.parents.map(x=>x.sha),[cfg.core]));
 add("author_final_git_commit",I.metadata.author_final_commit.sha===cfg.author_final&&eq(I.metadata.author_final_commit.parents.map(x=>x.sha),["9c85fbcafcad8103927dc45ded17d6e59f02fcd0"]));
 add("bound_source_alias",binding.source_origin===cfg.core&&binding.audit_origin===cfg.core&&binding.reviewed_commit===cfg.core);
 add("source_pin_and_path",pinok(src,api.source)&&api.source.path===R("current-source").path&&api.source_origin===cfg.core);
 add("audit_pin_and_path",pinok(audit,api.audit)&&api.audit.path===R("current-audit").path&&api.audit_origin===cfg.core);
 add("core_binding_files",binding.source_core_files.length===9);
 const leaves=[...I.metadata.core_directory,...I.metadata.source_directory,...I.metadata.diagnostic_directory];
 for(const f of binding.source_core_files){const actual=leaves.find(x=>x.path===cfg.prefix+"/"+f.path);const r=I.references.find(x=>x.commit===cfg.core&&x.path===cfg.prefix+"/"+f.path);add("actual_core_leaf:"+f.path,!!actual&&actual.sha===f.git_blob&&actual.size===f.bytes);add("complete_core_body:"+f.path,!!r&&pinok(get(r.id),f));}
 add("all32_declarations",Object.keys(decl).length===32);
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 add("one_direct_import",eq(imports,["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming"])&&eq(imports,deps.direct_imports));
 add("strict_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)&&audit.includes(x)));
 add("no_new_axioms_or_holes",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(src)&&!/^\s*axiom\b/m.test(src));
 add("source_only_marked",src.includes("SOURCE_ONLY_UNCOMPILED")&&J("current-status").native_status==="PENDING");
 const eps=api.endpoints,counts=[7,8,11],bytes=[192,207,247],maps=["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"];
 add("three_endpoints_and_numeric_imports",eps.length===3&&api.explicit_imported_types===3&&api.full_type_count===3);
 const parsed={};
 for(let i=0;i<eps.length;i++){
  const ep=eps[i],name=ep.split(".").pop(),raw=rawType(src,name);parsed[ep]=raw;
  add("raw_source:"+name,raw===api.raw_public_types[ep]&&H(raw).bytes===bytes[i]);
  add("raw_audit:"+name,audit.includes("example"+raw+":= by")&&raw===api.raw_expanded_types[ep]);
  add("full_trim:"+name,raw.trim()===api.full_public_types[ep]&&raw.trim()===api.full_expanded_types[ep]);
  add("argument_count:"+name,api.argument_order[ep].length===counts[i]&&api.explicit_argument_counts[ep]===counts[i]);
  add("audit_exact_caller:"+name,audit.includes("exact "+ep+" "+api.argument_order[ep].join(" ")));
  add("source_axiom_print:"+name,src.split("#print axioms "+ep).length-1===1);
  add("audit_axiom_print:"+name,audit.split("#print axioms "+ep).length-1===1);
 }
 for(const map of maps)add("complete_map_keys:"+map,eq(Object.keys(api[map]).sort(),[...eps].sort()));
 const coreApi=J("core-API_BINDINGS.json");
 for(const map of [...maps,"argument_order","explicit_argument_counts"])add("binding_preserves_map:"+map,eq(api[map],coreApi[map]));
 add("18_literal_helpers",deps.literal_helpers.length===18);
 for(const h of deps.literal_helpers){
  const r=I.references.find(x=>x.commit===h.source.ref&&x.path===h.source.path);
  const donor=declarations(get(r.id))[h.name];
  add("literal_helper:"+h.name,decl[h.name]===donor);
  add("whole_helper_pin:"+h.name,pinok(decl[h.name],h.declaration)&&pinok(get(r.id),h.source)&&h.new_credit===0);
 }
 const a=deps.adapted_helper,old=declarations(get("task53-source"))[a.old_name];
 add("adapted_complete_before",old===a.old_declaration);
 add("adapted_complete_after",decl[a.new_name]===a.new_declaration);
 add("adapted_exact_forward",old.replaceAll(a.old_name,a.new_name).replace("nextColumns p L 2 = 15","nextColumns p L 2 = 17")===a.new_declaration);
 add("adapted_exact_inverse",a.new_declaration.replaceAll(a.new_name,a.old_name).replace("nextColumns p L 2 = 17","nextColumns p L 2 = 15")===old);
 const supplier=deps.task51,sa=J("task51-api"),sg=J("task51-genuine");
 add("supplier_current_genuine",sg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&sg.checks_failed===0&&sg.source_origin===supplier.source.ref&&sg.audit_origin===supplier.audit.ref);
 for(const map of maps)add("supplier_complete_map:"+map,eq(sa[map],sg[map]));
 add("supplier_exact_selected_type",sa.full_public_types[supplier.selected_endpoint]===supplier.full_type&&rawType(get("task51-source"),"actual196_thirteen_eighteen_impossible")===supplier.raw_type&&supplier.raw_type.trim()===supplier.full_type);
 add("supplier_width4",supplier.full_type.includes("(hW : 4 ≤ W)")&&eq(supplier.explicit_callers,["(k-1)","L","p","hp","hL","hp0","hp1"]));
 add("same_actual_supplier_call",decl.actual_four_thirteen_fifteen_small_impossible.includes("FourThirteenElevenOneIncoming.actual196_thirteen_eighteen_impossible\n        (k-1) L p hp hL hp0 hp1"));
 add("supplier_transitive_base_imports",eq([...get("task51-source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 add("accepted_first_one_supplier",decl.admissible_one_three_eight_fourth_le_sixteen.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 const scalarSpecs={
 ng_one_one_twelve:["NgCell x 1 1 12 l h","x = 15 ∧ l = 1 ∧ h = 1"],
 ng_one_one_one_plus_five:["(hw : w ≤ 1)","NgCell x 1 1 (1+5*w) l h","x = 10+2*w ∧ l = 1 ∧ h = w"],
 ng_one_one_ten_plus_two:["(hw : w ≤ 1)","NgCell x 1 1 (10+2*w) l h","x = 14+w ∧ l = 1 ∧ h = 1"],
 ng_zero_one_fourteen_plus:["(hw : w ≤ 1)","NgCell x 0 1 (14+w) l h","x = 17 ∧ l = 1 ∧ h = w"],
 growing_one_three_eight_third:["b = (x+c)/10","8 = (x+a)%10+(2+9*a+b)%10","x = 6+9*b ∧ (x+a)/10 = b"]
 };
 for(const [name,terms] of Object.entries(scalarSpecs)){add("new_scalar_obligations:"+name,terms.every(t=>decl[name].includes(t)));add("free_scalar_binary_cases:"+name,!decl[name].includes("let ")&&decl[name].includes("rcases"));}
 const profileSpecs={
 nine_seven_twelve_profile:["carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 13 ∧ p 2 = 15 ∧ p 3 = 10+2*w","[0,0,1,1,1]","[0,1,1,1,w]","ng_cell p L 3 1 1 (1+5*w)"],
 nongrowing_four_thirteen_fifteen_profile:["p 0 = 2 ∧ p 1 = 6 ∧ p 2 = 17 ∧ p 3 = 14+w","[0,0,0,1,1]","[0,0,1,1,1]","ng_cell p L 3 1 1 (10+2*w)"],
 two_six_seventeen_profile:["carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 3 ∧ p 2 = 8 ∧ p 3 = 17","[0,0,0,0,1]","[0,0,0,1,w]","ng_cell p L 3 0 1 (14+w)"]
 };
 for(const [name,terms] of Object.entries(profileSpecs)){add("profile_complete_correlated_data:"+name,terms.every(t=>decl[name].includes(t)));add("profile_four_fit_cells:"+name,[0,1,2,3].every(i=>decl[name].includes("ng_cell p L "+i))&&decl[name].includes("(hL : 4 ≤ L)"));}
 const bound=decl.admissible_one_three_eight_fourth_le_sixteen;
 add("growing_bound_head_and_second",bound.includes("change p 0 = 10 at hp0")&&bound.includes("growing_one_three_second_scalar (p 1) a b"));
 add("growing_bound_third_and_lowcarry",bound.includes("growing_one_three_eight_third (p 2) a b c")&&bound.includes("have hl3 : carry p 3 = b"));
 add("growing_bound_residues",bound.includes("Nat.mod_lt (p 3+b)")&&bound.includes("(6+9*b+c)%10 ≤ 7"));
 add("let_bit_named_equalities",bound.includes("rcases hb01 with hb0 | hb1")&&bound.includes("rw [hb0]")&&bound.includes("rw [hb1]"));
 add("actual_bound_same_join",decl.actual196_one_three_eight_fourth_le_sixteen.includes("actual_predecessor k W d hk hcanon hW")&&decl.actual196_one_three_eight_fourth_le_sixteen.includes("rw [hpjoin 3 (by omega)] at hbound"));
 const actuals=["actual_two_six_seventeen_small_impossible","actual_four_thirteen_fifteen_small_impossible","actual196_nine_seven_twelve_small_fourth_impossible"];
 for(const name of actuals){const d=decl[name];add("actual_positive_and_earlier_clock:"+name,d.includes("actual_positive_clock k W d hcanon hW")&&d.includes("k-1 < k"));add("same_full_predecessor:"+name,d.includes("⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩")&&d.includes("actual_predecessor k W d hk hcanon hW"));add("same_width_transport:"+name,d.includes("have hLW : L = W")&&d.includes("simpa only [nextWidth,if_pos hpng] using hpnext")&&d.includes("subst L"));add("same_four_index_joins:"+name,[0,1,2,3].every(i=>d.includes("hpjoin "+i+" (by omega)")));}
 add("same_w_first_continuation",decl.actual196_nine_seven_twelve_small_fourth_impossible.includes("(k-1) W p w hp hW hw hp0 hp1 hp2 hp3"));
 add("same_w_second_continuation",decl.actual_four_thirteen_fifteen_small_impossible.includes("(k-1) W p w hp hW hw hp0 hp1 hp2 hp3"));
 add("terminal_bound_and_17",decl.actual_two_six_seventeen_small_impossible.includes("(k-1) W p hp hW hp0 hp1 hp2")&&decl.actual_two_six_seventeen_small_impossible.trimEnd().endsWith("omega"));
 const diag=J("current-diagnostic");add("saved_diagnostic_attribution",diag.runs===1&&diag.assignments===684&&diag.eligible===15&&diag.failures.length===0);
 add("no_diagnostic_reexecution",I.operations.scalar_enumeration===0&&I.operations.author_suite===0&&I.operations.old_proof_suite===0);
 add("all_operations_zero",Object.values(I.operations).every(x=>x===0));
 add("reviewer_distinct_and_donor_participation_disclosed",I.reviewer.current_source_author===false&&I.reviewer.agent==="/root/verification_access"&&I.reviewer.prior_task50_review_author===true&&I.reviewer.prior_task51_limited_scalar_consultation===true);
 const failures=rows.filter(x=>!x.pass);return {schema:"p196-serotine134-nine-seven-twelve-current-source-checks-v1",checks_passed:rows.length-failures.length,checks_failed:failures.length,checks:rows,failures,scalar_enumerations:0,lean_compilations:0};
}
module.exports={checkSource};
