function checkActualQ14(I,U,splitArgs){
 const out=[],q=(name,pass)=>out.push({name,pass:!!pass}),get=r=>I.pool[I.roles[r]].body,m=I.operand_map;
 const s=get("source"),a=get("audit"),p=get("parent_source"),raw=get("raw_source"),old="actual_high_seventeen_zero_b_sixteen_ten_guard";
 const section=(v,n)=>{const st=v.indexOf("theorem "+n),b=v.indexOf(":= by\n",st),end=v.indexOf("\n#print axioms",b);return{type:v.slice(st,b).trimEnd(),proof:v.slice(b+6,end),start:st,body:b,end};};
 const ss=section(s,m.endpoint),ps=section(p,old),aa=section(a,"audit_"+m.endpoint);
 const identity=(body,rec)=>{const x=U.rawIdentity(U.utf8Encode(body));return x.computed_git_blob===(rec.computed_git_blob||rec.git_blob)&&x.sha256===rec.sha256&&x.bytes===rec.bytes;};
 q("Selected complete source/audit identities",identity(s,I.selected.source)&&identity(a,I.selected.audit));
 q("Full selected public type",ss.type===m.full_public_type.trimEnd());
 q("Original13 header exact with only selected branch14",m.selected_header===m.original_header.replace(old,m.endpoint).replace("q 13=10 →","q 13=14 →")&&ss.type.startsWith(m.selected_header));
 q("Only13 original caller inputs",m.named_parameters.length===7&&m.original_actual_arrows.join(" ")==="hPal hF7 hF8 hF9 hF10 hF11"&&m.original_actual_arity===13);
 q("Raw selected full60 header present",raw.includes(m.raw_public_header));
 const rb=raw.indexOf(":= by\n",raw.indexOf(m.raw_public_header)),rawResult=raw.slice(raw.indexOf(m.raw_public_header)+m.raw_public_header.length,rb).trimEnd();
 q("Whole rawQ14 result retained literally",rawResult.trim()===m.raw_conclusion.trim()&&ss.type.replace(/\s/g,"")===(m.selected_header+"("+m.instantiated_raw_conclusion+") ∧ ("+m.choices+")").replace(/\s/g,""));
 q("Exact raw numerical specialization",m.instantiated_raw_conclusion===m.raw_conclusion.replace(/\bL\b/g,"W").replace(/\bi\b/g,"10").replace(/\bf\b/g,"ff"));
 q("Six inherited private helpers literal",m.copied_helpers.length===6&&m.copied_helpers.every(x=>s.includes(x.body)&&p.includes(x.body)));
 q("Complete inherited actual frame literal",s.includes(m.copied_frame.body)&&p.includes(m.copied_frame.body));
 q("One new one-Nat scalar helper",s.includes(m.new_helper.body)&&(s.match(/private theorem /g)||[]).length===7&&m.new_helper.nat_variables===1&&/\(x : Nat\)/.test(m.new_helper.body));
 q("Scalar helper bounds and residue hypotheses",m.new_helper.body.includes("(hLo : 4≤x) (hHi : x≤13) (hTwo : x%5≠2) (hThree : x%5≠3)")&&m.new_helper.body.includes("x=4 ∨ x=5 ∨ x=6 ∨ x=9 ∨ x=10 ∨ x=11"));
 const cs=s.indexOf(m.raw_callee,ss.body)+m.raw_callee.length,ce=s.indexOf("  rcases scalar_actual_guards_fourteen_fifteen",cs),ops=splitArgs(s.slice(cs,ce));
 q("Full60 raw operand order",ops.length===60&&m.raw_operands.length===60&&ops.every((v,i)=>v===m.raw_operands[i].operand));
 q("Q14 is a returned inlet",ops[59]==="hQFourteen"&&ss.proof.includes("  intro hQEleven hDSixteen hQFourteen\n"));
 q("Exactly one new raw application",s.split(m.raw_callee).length===2);
 const stop="  have hProjection := hResult";
 const pp=ps.proof.slice(0,ps.proof.indexOf(stop)),sp=ss.proof.slice(0,ss.proof.indexOf(stop));
 const oldCallee="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext.three_growing_zero_following_b_sixteen_ten_next";
 q("Full actual proof through guard14 preserved",sp===pp.replace(oldCallee,m.raw_callee).replace(/\bhQTen\b/g,"hQFourteen"));
 q("Whole proof matches complete construction",ss.proof.trimEnd()===m.selected_proof.replace(/^:= by\n/,"").trimEnd());
 q("Raw six fields preserve exact upper S14",ss.proof.includes("⟨hBase,_hNoBackSixteen,_hUUpper,_hRUpper,_hQUpper,hSUpper⟩"));
 q("Nine parent fields and low S14 projection",ss.proof.includes("⟨_hOld,_hHR,_hATET,_hFT,_hAH,_hFH,hLow,hRows,_hQMapH⟩")&&ss.proof.includes("⟨_hLA14,_hLE14,_hLD14,_hLU14,_hLR14,_hLQ14,hSLowH⟩")&&ss.proof.includes("have hSLow14 : carry s 14=1 := hSLowH"));
 q("Q10 Q11 Q15 alternatives rejected by their actual equality",["10","11","15"].every(n=>ss.proof.includes("(by decide : ("+n+" : Nat)≠14)")&&ss.proof.includes("(h"+n+".2.2.1.symm.trans hQFourteen)")));
 q("Q14 lower bound comes from retained row",ss.proof.includes("⟨_hUT,_hRT,_hQT,_hST,_hBDH,_hBUH,_hBRH,_hDE,\n          _hULo,_hUHi,_hRHi,hSLo,_hSHi⟩")&&ss.proof.includes("      exact hSLo"));
 q("Existing guard14 supplies exact residue call",ss.proof.includes("scalar_guard_low_one (s 14) (backCarry s (N+1) 15)\n      (carry v 14+backCarry v (N+1) 15)\n      (by simpa only [hSLow14] using hGuard14)"));
 q("New scalar corollary consumes both exact bounds and residues",ss.proof.includes("scalar_q14_guard_values (s 14) hSLower hSUpper\n    hResidue14.1 hResidue14.2"));
 q("Complete raw result returned with six-value condition",ss.proof.trimEnd().endsWith("exact ⟨hResult,hSValues⟩")&&m.choices==="s 14=4 ∨ s 14=5 ∨ s 14=6 ∨ s 14=9 ∨ s 14=10 ∨ s 14=11");
 q("No new public arithmetic solver",!/\b(omega|native_decide|linarith|nlinarith)\b/.test(ss.proof));
 q("No proof placeholders or custom axioms",!/\b(sorry|admit|axiom|unsafe|implemented_by)\b/.test(s+"\n"+a));
 q("One public source and imported audit",(s.match(/^theorem /gm)||[]).length===1&&(a.match(/^theorem /gm)||[]).length===1);
 q("Full imported audit repeats entire statement",aa.type===ss.type.replace("theorem "+m.endpoint,"theorem audit_"+m.endpoint));
 const full=m.module+"."+m.endpoint,ai=aa.proof.indexOf(full)+full.length,aops=splitArgs(aa.proof.slice(ai));
 q("Exact16 audit application",aops.join(" ")==="t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hQEleven hDSixteen hQFourteen");
 q("Audit introductions preserve six original and three returned arrows",aa.proof.startsWith("  intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQFourteen\n"));
 q("Both full axiom queries",s.includes("#print axioms "+full)&&a.includes("#print axioms audit_"+m.endpoint));
 for(const [iv,label]of[[I.creation_inverse,"creation"],[I.donor_inverse,"donor"]]){q(label+" shape2/2/2",iv.pair_count===2&&iv.stage_count===2&&iv.position_count===2);for(let j=0;j<2;j++){const v=iv.stages[j],pair=iv.pairs[j];q(label+" complete reversible pair"+j,v.position_utf16===0&&v.before_text===pair.before.body&&v.after_text===pair.after.body&&identity(v.before_text,v.before_record)&&identity(v.after_text,v.after_record));}}
 const bad=[];for(const[sha,v]of Object.entries(I.pool)){if(!identity(v.body,v.record)||(v.record.computed_git_blob||v.record.git_blob)!==sha)bad.push(sha);}
 q("Every complete merged body has exact identity",bad.length===0);
 q("Closed template and raw peer selected without replay",I.roles.parent_peer_index==="d5252d91e239311ebb702cde991b81b37644c0c5"&&I.roles.raw_peer_index==="886a133fe6d837f3244a708cbd758db6249e495a"&&I.operations.parent_author_replays===0&&I.operations.parent_peer_replays===0&&I.operations.raw_peer_replays===0);
 q("No native result or hidden execution",I.native_result===null&&I.observed_axioms===null&&I.object===null&&I.operations.native===0&&I.operations.finite_search===0);
 return{schema:"p196-root179-actual13-q14-source-observations-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out,check_count:out.length,failures:out.filter(x=>!x.pass),bad_pool_keys:bad,native:0,parent_replays:0,finite_search:0};
}
