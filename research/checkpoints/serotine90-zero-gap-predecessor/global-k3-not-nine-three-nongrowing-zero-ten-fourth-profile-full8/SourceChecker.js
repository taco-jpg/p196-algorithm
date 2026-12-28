function checkG1ZeroTenFourth433(I,U) {
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),B=r=>I.pool[I.roles[r]].body;
 const norm=s=>s.replace(/\s+/g," ").trim(),E=I.expectations,S=B("source"),A=B("audit"),P=B("parent_source");
 for(const [g,x] of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(x.body,33554432));C("body:"+g,r.computed_git_blob===g&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256);}
 const pub=(s,n)=>{const p=s.indexOf("theorem "+n+"\n"),q=s.indexOf(" := by\n",p),h=s.slice(p,q),k=h.indexOf(" :\n");return{binders:h.slice(("theorem "+n+"\n").length,k),type:h.slice(k+3),proof:s.slice(q+" := by\n".length,s.indexOf("\n#print axioms",q))};};
 const cur=pub(S,E.theoremName),old=pub(P,"global_not_nine_three_nongrowing_zero_second_coefficients");
 C("original8",cur.binders===old.binders&&cur.binders===E.common);
 C("whole-parent",cur.type===E.fullType&&cur.type.includes("("+old.type.trim()+") ∧"));
 C("parent-type",old.type===E.parentType);
 C("two-exact-imports",S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients\nimport P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper\n"));
 C("single-parent-call",(cur.proof.match(/global_not_nine_three_nongrowing_zero_second_coefficients/g)||[]).length===1);
 C("sole-new-selection",cur.proof.includes("intro p L hHistory hEleven hcU hcT hcR hZero hGTen\n")&&!cur.proof.includes("hZero hUTen hGTen"));
 C("same-prior-u-alternatives",cur.proof.includes("hParent.1.2 p L hHistory hEleven hcU hcT hcR hZero"));
 C("same-refined-g-alternatives",cur.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero"));
 C("internal-u2-selection",cur.proof.includes("(columnSum p L 2) (columnSum g W 2) hPrior.2 hSets.2.1 hGTen"));
 C("same-history-clock",cur.proof.includes("canonical_admissible (orbit 196 (t-6)) p L hp"));
 C("same-q-width-map",cur.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero")&&cur.proof.includes("Q u L i=columnSum g W i"));
 C("actual-predecessor",cur.proof.includes("numeric196_width_bounds (t-7)")&&cur.proof.includes("Canonical (step (orbit 196 (t-7))) p L"));
 C("common-frame-bound",B("selected_return").includes("110 ≤ T ∧ Canonical (orbit 196 T) D ell"));
 C("incoming-width-derived",cur.proof.includes("have hN4 : 4≤N := fourth_incoming_width t N ht hLower"));
 C("canonical-clock-identity",cur.proof.includes("rw [fourth_predecessor_clock t ht]"));
 C("canonical-width-api",B("canonical_columns").includes("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"));
 C("nextwidth-join",cur.proof.includes("(step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep")&&cur.proof.includes("rw [hNL]\n      exact hi"));
 C("canonical-column-join",cur.proof.includes("(hRep i hiNext).symm.trans (hSame i hiNext)"));
 const incomingCall="have hUpper := incoming_one_seven_ten_fourth_upper A N hA hN4\n    ((hActualMap 0 hu.1).trans hU0)\n    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)\n    ((hActualMap 2 (index_two_lt L hL3)).trans hUTen)";
 C("incoming-seven-operands",cur.proof.includes(incomingCall));
 C("incoming-output-transfer",cur.proof.includes("rw [hActualMap 3 hI3] at hUpper"));
 C("incoming-full7-audit",norm(B("incoming_audit")).includes("a N ha hN h0 h1 h2"));
 C("incoming-source-bound",B("incoming_source").includes("(hN : 4≤N)")&&B("incoming_source").includes("nextColumns a N 3≤14"));
 C("literal-support-call",cur.proof.includes("second_column_data u L hu hL3 hcU hcT hcR hQEleven"));
 C("literal-third-call",cur.proof.includes("third_column_data u L hu hL3 hcU hcT hcR hQEleven"));
 C("third-same-inputs",cur.proof.includes("rw [hU1,hT1,hR1,hUBack,hTBack,hRBack,hUTen,hQTen] at hThird"));
 C("three-physical-windows",["u L 3 hI3 hu.2.2.2.1","(T u L) L 3 hI3 hT.2.2.2.1","(R u L) L 3 hI3 hR.2.2.2.1"].every(x=>cur.proof.includes("folded_carry_transition "+x)));
 C("three-physical-emissions",["u L 3 hI3 hu.2.2.2.1 hcU","(T u L) L 3 hI3 hT.2.2.2.1 hcT","(R u L) L 3 hI3 hR.2.2.2.1 hcR"].every(x=>cur.proof.includes("folded_emission_no_overflow "+x)));
 C("all-current-low-inputs",["hULow3","hTLow3","hRLow3"].every(x=>cur.proof.includes(x)));
 C("all-next-bit-bounds",["hUpper hUBound hTBound hRBound hUWindow.symm hTWindow.symm hRWindow.symm","hUEmit hTEmit hREmit"].every(x=>cur.proof.includes(x)));
 C("g3-same-map",cur.proof.includes("have hG3 : columnSum g W 3=9 := (hQMap 3 hI3).symm.trans hQ3"));
 const tuple="⟨hUTen,hT2,hR2,hGTen,hUBack3,hTBack3,hRBack3,\n    hULow3,hTLow3,hRLow3,hU3,hT3,hR3,hG3,\n    hUBack4,hTBack4,hRBack4,hULow4,hTLow4,hRLow4⟩";
 C("complete20-result",cur.proof.includes(tuple));
 C("public-solver-free",!/\bomega\b|\bunfold\b/.test(cur.proof));
 const decl=(s,n)=>{const p=s.indexOf("private theorem "+n+" "),qs=[s.indexOf("\n\nprivate theorem ",p+1),s.indexOf("\n\n/--",p+1)].filter(x=>x>=0);return p<0?null:s.slice(p,Math.min(...qs)).trim();};
 for(const n of E.copies){const donor=n==="scalar_carry_one_lower"?B("canonical_donor"):P;C("literal-copy:"+n,decl(S,n)!==null&&decl(S,n)===decl(donor,n));}
 const names=[...S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 C("all-private-declarations-covered",JSON.stringify(names)===JSON.stringify([...E.copies,...E.new_helpers]));
 const M=JSON.parse(B("manual"));
 C("all13-helper-assessments",M.new_helper_assessments.length===13&&M.new_helper_assessments.every(x=>typeof x.assessment==="string"&&x.assessment.trim()!==""));
 C("new-solver-max3",M.new_helper_assessments.filter(x=>x.kind==="small_scalar_implication").length===11&&M.new_helper_assessments.filter(x=>x.kind==="small_scalar_implication").every(x=>x.nat_values<=3));
 C("two-solver-free-assemblies",JSON.stringify(M.new_helper_assessments.filter(x=>x.kind==="solver_free_assembly").map(x=>x.nat_values))==="[5,7]");
 const ex=A.split("\nexample\n").slice(1).map(x=>x.split("\n#print axioms")[0].trim());
 C("three-full-audits",ex.length===3);
 const hs=[E.common+" :\n"+E.fullType,E.common+"\n"+E.history+" :\n    "+E.conditional,E.common+"\n"+E.history+"\n    (hGTen : columnSum g W 2=10) :\n    "+E.profile];
 const call=E.theoremName+" t ell W d e g hCommon hK3",hist="p L hHistory hEleven hcU hcT hcR hZero";
 const cs=[call,"("+call+").2 "+hist,"("+call+").2 "+hist+" hGTen"];
 for(let i=0;i<3;i++){const j=(ex[i]||"").indexOf(" :=\n");C("audit-type:"+[8,16,17][i],j>=0&&norm(ex[i].slice(0,j))===norm(hs[i]));C("audit-call:"+i,j>=0&&norm(ex[i].slice(j+" :=\n".length))===norm(cs[i]));}
 C("source-query",S.includes("#print axioms "+E.theoremName));C("audit-query",A.includes("#print axioms "+E.theoremName));
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 C("no-bypass",![S,A].some(x=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean(x))));
 const first=JSON.parse(B("first_complete"));C("first-pair-unchanged",first.source.body===S&&first.audit.body===A);
 C("full-drafts-preserved",first.first_draft.source.body===B("draft_source")&&first.first_draft.audit.body===B("draft_audit"));
 const inv=JSON.parse(B("inverse")),apply=(s,es)=>{for(const e of es){if(s.slice(e.offset,e.offset+e.remove.length)!==e.remove)throw Error("edit-position");s=s.slice(0,e.offset)+e.insert+s.slice(e.offset+e.remove.length);}return s;};
 C("inverse-counts",JSON.stringify(inv.counts)===JSON.stringify(E.inverse_counts));
 for(const pair of inv.pairs){let v=inv.pool[pair.original].body;try{for(const st of pair.stages){C("inverse-before:"+st.id,v===inv.pool[st.before].body);v=apply(v,st.forward);C("inverse-after:"+st.id,v===inv.pool[st.after].body);}C("inverse-selected:"+pair.id,v===inv.pool[pair.selected].body);for(const st of [...pair.stages].reverse()){v=apply(v,st.reverse);C("inverse-reverse:"+st.id,v===inv.pool[st.before].body);}C("inverse-original:"+pair.id,v===inv.pool[pair.original].body);}catch(e){C("inverse-error:"+pair.id,false);}}
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-g1-zero-ten-fourth-source-checks433-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON",checks,count:checks.length,passed:checks.length-failed.length,failed,source_only:true,native:0,ancestor_replay:0};
}