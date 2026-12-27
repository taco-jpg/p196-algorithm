function reviewRefinement(input,U){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:defsGitBlob(b,U)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const raw=(s,n)=>{const at=s.indexOf("theorem "+n);if(at<0)throw Error(n);const st=at+("theorem "+n).length;return s.slice(st,s.indexOf(":= by",st));};
 const auditTypes=[];let m;const re=/^example\b/gm;while((m=re.exec(input.audit))){const a=m.index+7;auditTypes.push(input.audit.slice(a,input.audit.indexOf(":= by",a)));}
 function binders(t){let i=0,out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]!=="(")break;let depth=1,j=i+1;for(;j<t.length&&depth;j++){if(t[j]==="(")depth++;if(t[j]===")")depth--;}if(depth)throw Error("Unbalanced caller");const body=t.slice(i+1,j-1),colon=body.indexOf(":");out.push(...body.slice(0,colon).trim().split(/\s+/));i=j;}return out;}
 const full=input.names.map(n=>raw(input.source,n));
 C("source_actual_pin",eq(H(input.source),input.sourcePin));
 C("audit_actual_pin",eq(H(input.audit),input.auditPin));
 C("two_public_endpoints",(input.source.match(/^theorem /gm)||[]).length===2);
 C("three_private_helpers",(input.source.match(/^private theorem /gm)||[]).length===3);
 C("two_explicit_audit_examples",auditTypes.length===2);
 for(let i=0;i<2;i++){C("raw_type_equal_"+i,full[i]===auditTypes[i]);C("raw_type_bytes_"+i,H(full[i]).bytes===[234,16230][i]);C("argument_order_"+i,eq(binders(full[i]),input.argumentOrder[i]));C("audit_direct_application_"+i,input.audit.includes("exact "+input.module+"."+input.names[i]+" "+input.argumentOrder[i].join(" ")));}
 const marker="          b7 = 0 ∧ 9 ≤ W ∧",oldmarker="          9 ≤ W ∧";
 C("unique_new_conjunct",full[1].split(marker).length===2);
 C("exact_five_byte_format_prefix",full[1].startsWith("\n    \n    ")&&H("\n    ").bytes===5);
 C("parent_raw_type_literal_inverse",full[1].slice(5).replace(marker,oldmarker)===input.parentRawType);
 C("only_eleven_new_conjunct_bytes",H(marker).bytes-H(oldmarker).bytes===11);
 C("parent_raw_type_exact16214",H(input.parentRawType).bytes===16214);
 C("public_first_is_next_lower_bound",full[0].trim().endsWith("11 ≤ nextColumns (columnSum d W) W 3"));
 C("imports_exact",eq(input.source.split("\n").filter(x=>x.startsWith("import ")),input.imports));
 C("strict_options_literal",eq(input.source.split("\n").filter(x=>x.startsWith("set_option ")),input.options));
 C("no_prohibited_proof_tokens",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source));
 C("source_axiom_queries_exact",eq(input.source.split("\n").filter(x=>x.startsWith("#print axioms ")),input.names.map(n=>"#print axioms "+n)));

 C("same_parent_call",input.source.includes("ThreeTenFourteenFiveNineContinuations.actual196_three_ten_fourteen_five_nine_continuations\n      k W a d ha hcanon h0 h1 h2"));
 C("same_clock_supplier_call",input.source.includes("SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile\n      k W 7 d hcanon hW (by decide) h0 h1 h2"));
 C("accepted_selected_growth_call",input.source.includes("k W 1 1 d hk3 hcanon hW (by decide) (by decide) h0 hsecond hthird"));
 C("same_actual_q_call",input.source.includes("actual_upper_seven_fourth_zero (k-2) (W-1) q hcanQ"));
 C("same_r7_selection_call",input.source.includes("(k-7) N7 a7 b7 r7 hcanR7 hN5 ha7 hb7 hr0 hr1 hr2 hnext3"));
 C("nongrowth_returned_literal",input.source.includes("· exact Or.inl hng7"));
 C("retained_s14_reflected_cut",input.source.includes("(columnSum s14 (M-1)) (M-1) hadmS14 (by omega) hscuts.2.2.2"));
 C("same_join_transports_fourth",input.source.includes("rw [hjoinR7 3 (by omega)]"));
 C("b7_only_added_to_same_growth_record",input.source.includes("hpre7,hlow7,hhigh7,hbits.2,hrest7"));
 C("correct_z_reflected_delay",input.source.includes("have hindexZ : (W-1)-1-2 = (W-1)-3 := by omega"));
 C("correct_q_reflected_delay",input.source.includes("have hindexQ2 : (W-1)-1-2 = (W-1)-3 := by omega"));
 C("correct_current_reflected_delay",input.source.includes("have hindexD2 : W-1-2 = W-3 := by omega"));
 C("saturation_fourth_bounds_written",input.source.includes("have hv3 : columnSum v W 3 ≤ 11")&&input.source.includes("have ht3 : columnSum t W 3 ≤ 4")&&input.source.includes("have hs3 : columnSum s W 3 = 9")&&input.source.includes("have hr3 : columnSum r W 3 = 9"));
 C("current_fourth_interval_written",input.source.includes("have hd3low : 15 ≤ columnSum d W 3")&&input.source.includes("have hd3high : columnSum d W 3 ≤ 16"));
 C("foundation_exact_accepted_source",eq(H(input.foundation),input.foundationPin));
 for(const [n,t]of Object.entries(input.foundationTypes))C("foundation_complete_type_"+n,input.foundation.includes(t));
 C("accepted_FiveNine_source_pin",eq(H(input.nineSource),input.nineSourcePin));
 C("accepted_FiveNine_receipt",input.nineReceipt.transcript_valid===true&&input.nineReceipt.verified_accepted_modules.includes("P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile"));
 C("accepted_reflected_cut_is_one_minus_b",input.nineSource.includes("= [0,0,1,1-b]"));
 C("clock_review_current_native_pending",input.clockReview.checks_failed===0&&input.clockReview.contract_checks_failed===0&&input.clockReview.native_acceptance===false&&input.clockReview.source_origin_commit==="cd5e947bf4592a4da8ba70b796ef8ac37818e740");
 C("parent_review_current_native_pending",input.parentReview.checks_failed===0&&input.parentReview.native_acceptance===false&&input.parentReview.reviewed_commit==="298d8394a579c180a4909a2d88c16bad3b8dced7");
 C("actual_pair_identity",input.sourceActual.sha==="57b5620e64c7c0041a5fe5d71a581ff910353cd1"&&input.sourceActual.parents.length===1&&input.sourceActual.parents[0].sha==="1049cd4202d879a5cc797f2251e830a139f10a6e");
 C("actual_pair_only_two_additions",input.sourceDelta.length===2&&input.sourceDelta.every(x=>!x.before&&x.after));

 C("actual_source_leaf_binding",input.sourceDelta.some(x=>x.path.endsWith("/sources/ThreeTenFourteenFiveNineGrowthRefinement.lean.txt")&&x.after.sha===H(input.source).git_blob&&x.after.size===H(input.source).bytes));
 C("actual_audit_leaf_binding",input.sourceDelta.some(x=>x.path.endsWith("/sources/ImportedAudit.lean.txt")&&x.after.sha===H(input.audit).git_blob&&x.after.size===H(input.audit).bytes));
 C("actual_author_final",input.authorActual.sha==="4a85d15be8b948427fde5be7b323dda11a604147"&&input.authorActual.parents.length===1&&input.authorActual.parents[0].sha==="e0c73a8ed70caf3eee68f527441c5a7d0e1b8400");
 C("actual_author_documentary_delta",input.authorDelta.length===50&&input.authorDelta.every(x=>!x.before&&x.after));
 C("author_static_reproduction_separate",input.authorReproduction.checks_passed===164&&input.authorReproduction.checks_failed===0);
 return {checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,rawTypes:full,rawTypePins:full.map(H),argumentOrders:full.map(binders),native_executed:false};
}

