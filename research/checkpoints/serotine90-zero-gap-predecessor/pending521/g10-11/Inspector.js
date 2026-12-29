function compareTenEleven(input, hash) {
 const b=input.bodies,checks=[],ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail}),n=s=>s.replace(/\s/g,"");
 const decl=(s,name)=>s.match(new RegExp("^theorem "+name+"\\n([\\s\\S]*?) := by\\n","m"))[1];
 const ex=s=>Array.from(s.matchAll(/^example\n([\s\S]*?) :=(?: by)?\n/gm),m=>m[1]);
 const splitType=s=>{const i=s.lastIndexOf(" :\n");return[s.slice(0,i),s.slice(i+3)];};
 const def=(s,name)=>s.match(new RegExp("^def "+name+"[^\\n]* :=\\n([\\s\\S]*?)(?=\\n\\n)","m"))[1];
 const sub=(s,map)=>s.replace(new RegExp("\\b(?:"+Object.keys(map).join("|")+")\\b","g"),x=>map[x]);
 function strip(s){s=s.trim();while(s[0]==="("){let d=0,j=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){j=i;break;}}if(j!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function ands(s){s=strip(s);let d=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(s[i]==="∧"&&d===0){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out.map(x=>x.trim());}
 for(const[k,r]of Object.entries(input.selected))ck("selected_identity_"+k,hash(b[k]).git_blob===r.git_blob);
 const names=["ten_eleven_fourth_ports","ten_eleven_fifth_classification","physical000_ten_eleven_fifth"],a=ex(b.raw_audit);
 ck("three_raw_exports_six_complete_examples",a.length===6&&(b.raw.match(/^theorem /gm)||[]).length===3);
 const profile=def(b.fourth_scalar,"FourthNineProfiles"),fourth=def(b.fourth_physical,"FourthNineResult"),fifth=def(b.raw,"TenElevenFifthResult"),scalar=def(b.raw,"TenElevenFifthScalars");
 const fcall="FourthNineProfiles (u 3) (v 3) (r 3) g3\n    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))";
 const expandedProfile=sub(profile,{a:"(u 3)",b:"(v 3)",c:"(r 3)",d:"g3",x:"(carry u (L - 4))",y:"(carry v (L - 4))",z:"(carry r (L - 4))"});
 const fullFourth=fourth.replace(fcall,"("+expandedProfile+")");
 const expanded=["("+sub(profile,{d:"g"})+") ∧\n a = 13 ∧ b = 7 ∧ c = 15 ∧ x = 1 ∧ y = 0 ∧ z = g - 10",scalar,"("+fullFourth+") ∧\n(let g4 := nextColumns (nextColumns (nextColumns u L) L) L 4\n"+fifth+")"];
 for(let i=0;i<3;i++){const d=decl(b.raw,names[i]),[h,r]=splitType(d);ck("raw_named_full_type_"+names[i],n(d)===n(a[2*i]));ck("raw_expanded_full_type_"+names[i],n(h+" :\n"+expanded[i])===n(a[2*i+1]));}
 const name="actual196000_terminal100_ten_eleven_fifth",[h,r]=splitType(decl(b.actual,name)),[ph,pr]=splitType(decl(b.parent,"actual196000_terminal100_ancestor_four_branches")),ae=ex(b.actual_audit),pe=ex(b.parent_audit);
 ck("actual_original21_header_literal",h===ph&&!/hD3|hD4/.test(h));
 ck("actual_named_complete_type",n(decl(b.actual,name))===n(ae[0]));
 const ar=ands(r),afr=ands(splitType(ae[1])[1]);
 ck("actual_whole_parent_first_literal",strip(ar[0])===pr.trim());
 const oldFull=ands(afr[0]);
 ck("actual_expanded_parent_both_complete_parts",oldFull.length===2&&n(strip(oldFull[0]))===n(strip(splitType(pe[1])[1]))&&n(strip(oldFull[1]))===n(strip(splitType(pe[2])[1])));
 const expectedNew="((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →\n (let u := columnSum p L\nlet g3 := columnSum g W 3\nlet g4 := columnSum g W 4\n"+fifth+"))";
 ck("actual_expanded_new_all_ports",n(strip(afr[1]))===n(strip(expectedNew)));
 ck("raw_whole_previous_fourth_retained",b.raw.includes("have hSavedFourth := hFourth")&&b.raw.includes("exact ⟨hSavedFourth, hU3"));
 ck("actual_previous_result_retained",b.actual.includes("refine ⟨hOld, ?_⟩"));
 ck("same_original_six_tuple_and_active_maps",b.actual.includes("obtain ⟨a, K, e, J, b, H, hWitness, _hSBound, hBranches, _hBoundary⟩ := hOld.2")&&b.actual.includes("hMapQ 4 hiL")&&b.actual.includes("hMap 4 hiW"));
 ck("derived_widths_not_new_premises",b.actual.includes("have hL5 : 5 ≤ L := hThird.1.2.1")&&b.actual.includes("have hK7 : 7 ≤ K := by simpa only [hKJ] using hProfile.1")&&b.actual.includes("have hWidth : W = L := hParents.1.1"));
 ck("public_band_and_upper_reused",b.raw.includes("(terminal_fourth_upstream_link a b c g x y z 1 4 0 hP hRef).2.2.2.1 hBand")&&b.actual.includes("have hUpper := growing_fourth_upper_of_third_three")&&!b.actual.includes("theorem growing_fourth_upper_of_third_three"));
 ck("auxiliary_scalar_not_terminal_premise",b.raw.includes("RefinedFourthScalars g 1 4 0")&&!h.includes("RefinedFourthScalars"));
 const publicBody=(s,name)=>s.match(new RegExp("^theorem "+name+"\\n[\\s\\S]*? := by\\n([\\s\\S]*?)(?=\\n(?:private theorem|theorem|def|#print|end))","m"))[1];
 ck("all_four_public_proofs_omega_zero",names.every(x=>!/\bomega\b/.test(publicBody(b.raw,x)))&&!/\bomega\b/.test(publicBody(b.actual,name)));
 ck("actual_whole_iterPairs_transport",b.actual.includes("change (iterPairs u L 3).2 i = columnSum g W i at h")&&b.actual.includes("[iterPairs, nextWidth, hcU, hcV, hcR, if_true]"));
 ck("exact_fourth_carry_and_fifth_emission_result",["carry u (L - 4) = 1","carry v (L - 4) = 0","carry r (L - 4) = g3 - 10","v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5)","r 4 = 2 * v 4 + carry v (L - 5)","g4 + 10 * (carry r 5 + (g3 - 10))"].every(x=>fifth.includes(x)));
 ck("both_requested_conditional_ranges",fifth.includes("g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11)")&&fifth.includes("g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13)"));
 ck("no_unverified_escape",["raw","actual"].every(k=>!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(b[k].replace(/\/-[\s\S]*?-\//g,""))));
 ck("four_axiom_reports",(b.raw_audit.match(/^#print axioms /gm)||[]).length===3&&(b.actual_audit.match(/^#print axioms /gm)||[]).length===1);
 ck("initial_public_types_unchanged",names.every(x=>decl(b.prior_raw,x)===decl(b.raw,x)));
 const providerBodies={Earlier000NineFourthScalar:b.fourth_scalar,Earlier000NineFourthPhysical:b.fourth_physical,Earlier000Terminal100AncestorFourBranches:b.parent,Earlier000TerminalFourthUpstreamLink:b.band,Earlier000HighThirteenFifthObstruction:b.upper};
 ck("all_five_provider_sources_exact_existing_context",input.providers.length===5&&input.providers.every(p=>hash(providerBodies[p.module.split(".").pop()]).git_blob===p.members.source.identity.git_blob));
 return{schema:"p196.ten-eleven-fifth.author-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,full_input_counts:[9,16,11,21],native_invocations:0,lean_parser_invocations:0,enumeration_invocations:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
