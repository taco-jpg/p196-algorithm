function checkNHighFive437(I,U) {
 const rows=[];const check=(name,pass,detail)=>rows.push({name,pass:!!pass,detail});
 const get=r=>I.pool[I.role_refs[r]];
 const S=get("source").body,A=get("audit").body,P=get("parent_source").body,C=get("cuts_source").body;
 const B=get("first_source").body,W=get("wordPrefix_provider").body;
 const norm=s=>s.replace(/\s+/g," ").trim();
 const decl=(s,name)=>{const p=s.indexOf("theorem "+name);if(p<0)throw Error("declaration "+name);const e=s.indexOf(" :=",p);if(e<0)throw Error("proof boundary "+name);return s.slice(p,e);};
 function splitHeader(h){let depth=0;for(let i=0;i<h.length;i++){const c=h[i];if(c==="("||c==="["||c==="{")depth++;else if(c===")"||c==="]"||c==="}")depth--;else if(c===":"&&depth===0)return{binders:h.slice(0,i).trim(),result:h.slice(i+1).trim()};}throw Error("type separator");}
 function firstWrapped(s){if(s[0]!=="(")throw Error("wrapped parent missing");let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return{inside:s.slice(1,i),tail:s.slice(i+1).trim()};}throw Error("wrapped parent boundary");}
 const name="n_one_one_two_two_high_five_parents",oldName="n_one_one_two_two_high_parents";
 const H=decl(S,name),PH=decl(P,oldName),SH=splitHeader(H),PO=splitHeader(PH),parts=firstWrapped(SH.result);
 const args=h=>[...h.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const expectedArgs=["n","t","hn","ht","a","m","N","M","ha","hm","hM","hWord"];
 const ai=JSON.parse(get("author_input").body),ar=JSON.parse(get("author_review").body);
 const identities=Object.entries(I.role_refs).map(([role,sha])=>{const x=get(role),r=U.rawIdentity(U.utf8Encode(x.body,33554432));return{role,pass:r.computed_git_blob===sha&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};});
 check("complete held-body identities",identities.every(x=>x.pass),identities);
 check("exact selected source/input bindings",I.role_refs.source==="4195f01dc629a6eed9cd529925550aeb02f2609b"&&I.role_refs.audit==="a5307e5049e4b74c7ece002a0b7bf2f87647e3f7"&&ai.selected_source.computed_git_blob===I.role_refs.source&&ai.audit.computed_git_blob===I.role_refs.audit&&ai.bodies.find(x=>x.record.computed_git_blob===I.role_refs.source).body===S&&ai.bodies.find(x=>x.record.computed_git_blob===I.role_refs.audit).body===A,"Exact selected pair and immutable author input");
 check("full12 and sole age strengthening",JSON.stringify(args(SH.binders))===JSON.stringify(expectedArgs)&&norm(SH.binders.replace(name,oldName).replace("(ht : 5 ≤ t)","(ht : 1 ≤ t)"))===norm(PO.binders),args(SH.binders));
 check("whole parent result retained",norm(parts.inside)===norm(PO.result)&&parts.tail.startsWith("∧")&&S.includes("refine ⟨hOld,?_⟩"),"One outer conjunct wraps the entire old result; hOld is returned unchanged");
 const expectedTail="∧ ((columnSum m M 4=8 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=17) ∨ (columnSum m M 4=8 ∧ (columnSum a N) 1=9 ∧ (columnSum a N) 2=11 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=8) ∨ (columnSum m M 4=9 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=9) ∨ (columnSum m M 4=9 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=18) ∨ (columnSum m M 4=9 ∧ (columnSum a N) 1=9 ∧ (columnSum a N) 2=11 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=9))";
 check("five exact correlated alternatives",norm(parts.tail)===norm(expectedTail),"Two output8 alternatives and three output9 alternatives; inherited carries remain in the first conjunct");
 const ep=A.indexOf("example "),ee=A.indexOf(" :=",ep);if(ep<0||ee<0)throw Error("audit boundary");
 const auditH=A.slice(ep,ee);
 check("full12 imported audit",norm(H.replace(/^theorem n_one_one_two_two_high_five_parents/,""))===norm(auditH.replace(/^example/,""))&&A.includes("n_one_one_two_two_high_five_parents n t hn ht a m N M ha hm hM hWord"),"Complete result and all twelve ordered operands");
 check("SAME parent call",norm(S).includes("NOneOneTwoTwoHighParents.n_one_one_two_two_high_parents n t hn (Nat.le_trans (by decide) ht) a m N M ha hm hM hWord"),"Same n,t,a,m,N,M and canonical witnesses");
 check("SAME cut full8 call and boundaries",norm(S).includes("OElevenSavedRankCuts.numeric_after_four_no_cut_prefix n (t-1) hn (age_five_clock t ht) a N ha (Nat.le_trans (by decide) hN8)")&&S.includes("4 ≤ t-1 := by omega"),"At t>=5, predecessor age>=4 and inherited N>=8 implies N>=5");
 check("exact phase and tail projections",S.includes("rcases hZero.2.2.2 with hTwo | hEleven")&&S.includes("hNine.2.2.2.1")&&S.includes("rcases hZero.2.2.2 with hLow | hHigh")&&S.includes("Or.inl hNineTail.2.1")&&S.includes("hNine.2.2.2.2.2.2"),"Manual conjunction audit retains the actual two/eleven and low/high tail branches");
 const cutText=C.slice(C.indexOf("def cutRoots : List Word := ")+27,C.indexOf("\nprivate",C.indexOf("def cutRoots")));
 const cutStart=C.indexOf("[",C.indexOf("def cutRoots")),cutEnd=C.indexOf("\n]",cutStart)+2;
 const cuts=JSON.parse(C.slice(cutStart,cutEnd));
 const expectedCuts=[[10,0,2,0,8],[10,0,11,0,8],[10,0,11,0,17],[10,0,11,9,17],[10,9,11,0,17],[10,9,11,9,17],[10,0,11,0,9],[10,0,11,0,18],[10,0,11,9,18],[10,9,11,0,18],[10,9,11,9,18]];
 check("literal prefix conversion and eleven cut list",JSON.stringify(cuts)===JSON.stringify(expectedCuts)&&W.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&W.includes("| n + 1 => q start :: segment q (start + 1) n")&&S.includes("change ¬ [(columnSum a N) 0,(columnSum a N) 1,(columnSum a N) 2,(columnSum a N) 3,(columnSum a N) 4] ∈")&&S.includes("rw [h0] at hCut"),"List5 is definitional; only the inherited first coefficient is rewritten");
 const hs=[...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
 const publicProof=S.slice(S.indexOf(" :=",S.indexOf("theorem "+name)));
 check("two bounded helpers and zero public solver",JSON.stringify(hs)===JSON.stringify(["age_five_clock","five_remaining"])&&S.includes("five_remaining (y a b c d : Nat)")&&!/\bomega\b|\bby_contra\b|\bsorry\b|\badmit\b|\bnative_decide\b|#eval/.test(publicProof),"One clock Nat and five selector Nat parameters; no rank/row evaluation invoked");
 const inv=JSON.parse(get("clock_inverse").body);
 let cur=B,stagesOK=inv.stages.length===3;
 for(const st of inv.stages){const occurrences=cur.split(st.old).length-1;stagesOK=stagesOK&&st.before===cur&&occurrences===1&&st.occurrences===1;const next=cur.replace(st.old,st.replacement);stagesOK=stagesOK&&next===st.after&&next.replace(st.replacement,st.old)===cur;cur=next;}
 check("complete preventive three-stage inverse",stagesOK&&cur===S&&decl(B,name)===H&&inv.audit_unchanged.computed_git_blob===I.role_refs.audit&&inv.native_before===0&&inv.first_source_check_before===0,"All original and selected bodies retained; public signature and audit unchanged");
 const first=JSON.parse(get("author_first_checks").body),focus=JSON.parse(get("author_focus_checks").body),corr=JSON.parse(get("author_correction").body);
 check("author first/focused history retained without replay",first.groups.filter(x=>x.status==="PASS").length===5&&first.groups.filter(x=>x.status==="FAIL").length===3&&focus.groups.length===3&&focus.groups.every(x=>x.status==="PASS")&&corr.edits.length===3&&ar.corrected_whole_invocations===0&&ar.source.computed_git_blob===I.role_refs.source&&ar.audit.computed_git_blob===I.role_refs.audit,"First5/3 and focused3 are history; no author code is invoked");
 check("exact imports and axiom-query interfaces",S.startsWith("import P196.Direct196Nongrowth.NOneOneTwoTwoHighParents\nimport P196.Direct196Nongrowth.OElevenSavedRankCuts\n")&&A.startsWith("import P196.Direct196Nongrowth.NHighFiveRemainingOParents\n")&&S.includes("#print axioms n_one_one_two_two_high_five_parents")&&A.includes("#print axioms P196.Direct196Nongrowth.NHighFiveRemainingOParents.n_one_one_two_two_high_five_parents"),"Only the new composition's query surfaces are inspected; unexecuted");
 return{schema:"p196-N-high-five-independent437-comparison-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",observations:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,checks:rows,qualification:"Source/interface/data identity review only. No author/model/row/inverse/rank/native execution or ancestor proof replay."};
}

