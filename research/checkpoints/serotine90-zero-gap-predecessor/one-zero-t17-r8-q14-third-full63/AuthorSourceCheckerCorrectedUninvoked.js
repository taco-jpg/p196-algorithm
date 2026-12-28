function checkQ14ThirdSource179(I,U,D){
 const C=[],add=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),key=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>key(a)===key(b),get=k=>I.pool[k].body,norm=s=>s.trim().replace(/\s+/g," ");
 for(const[sha,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole input "+sha,r.computed_git_blob===sha&&same(r,v.record));}
 const S=get(I.refs.source),A=get(I.refs.audit),P=get(I.refs.parent_source),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),F=JSON.parse(get(I.refs.first_complete));
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),up=D(get(I.refs.upstream_source),I.upstream_endpoint);
 add("Literal original63",n.header===p.header&&p.header===up.header&&n.args.length===63&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Exact header map",n.header===M.literal_header&&JSON.stringify(n.args)===JSON.stringify(M.ordered_arguments));
 add("Entire Q14second retained",n.result==="("+p.result+") ∧\n    ("+M.conditional+")"&&M.whole_parent_result===p.result);
 add("Complete result and proof",n.result===M.complete_result&&n.proof===M.complete_public_proof);
 add("Single exact parent call",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_application)&&norm(M.exact_parent_application)===I.parent_module+"."+I.parent_endpoint+" "+p.args.join(" "));
 add("Six returned conditions",n.proof.includes("intro hDT hRT hGuardT hQX hGuardZ hGuardK")&&n.proof.includes("refine ⟨hWhole, ?_⟩")&&M.new_caller_hypotheses.length===0&&!n.header.includes("hGuardK")&&!n.header.includes("hGuardZ")&&!n.header.includes("hDT :")&&!n.header.includes("hQX :"));
 add("No new room premise",!n.header.includes("i+10<L")&&!n.header.includes("i+11<L")&&!n.header.includes("s (i+11)"));
 add("Exact imports",S.match(/^import .+$/gm).join("\n")==="import "+I.parent_module+"\nimport P196.Direct196Nongrowth.GrowingLeadingColumns"&&A.startsWith("import "+I.module+"\n"));
 const documentation = "/-! SOURCE_ONLY_UNCOMPILED. Complete original63–69 applications; axiom query unrun. -/";
 add("No unproved terms",A.split(documentation).length===2&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A.replace(documentation,"")));
 add("Public solver absent",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations){const sha=c.donor.computed_git_blob||c.donor.git_blob;add("Literal donor "+c.name,S.includes(c.body)&&get(sha).includes(c.body)&&same(rec(c.body),c.record));}
 for(const h of M.new_scalar_helpers){const z=D(S,h.name);add("Exact helper "+h.name,z.declaration===h.body&&same(rec(h.body),h.record)&&typeof h.assessment==="string"&&h.assessment.length>0);add("Small scalar "+h.name,h.nat_argument_count<=5&&h.nat_arguments.length===h.nat_argument_count&&z.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" ")&&!z.header.includes("Nat → Nat"));}
 add("Private census",M.copied_declarations.length===11&&M.new_scalar_helpers.length===22&&(S.match(/^private (?:def|theorem) /gm)||[]).length===33);
 add("Exact parent projection",n.proof.includes("have hProfile := hWhole.2 hDT hRT hGuardT hQX hGuardZ")&&n.proof.includes("⟨hBQZ,_hBSZ,_hBVZ,hBEZ⟩")&&n.proof.includes("⟨hLDK,hBDK,hLUK,hBUK,hLRK,hBRK,hLQK,hLSK,hLVK,hLEK⟩"));
 add("R reflected upper at actual K",n.proof.includes("have hRUpper : r (i+11)≤9")&&n.proof.includes("hRc.2.2.2.2.2.2.2.2")&&n.proof.includes("hBRK,Nat.mul_zero,Nat.zero_add,Nat.add_assoc"));
 add("D U maps preserve next reflected bits",n.proof.includes("hLDK,hBDK,Nat.add_zero,Nat.add_assoc")&&n.proof.includes("hLUK,hBUK,Nat.add_zero,Nat.add_assoc")&&M.new_output.includes("u (i+11)=2*d (i+11)+1+backCarry d (L+3) (i+12)")&&M.new_output.includes("r (i+11)=2*u (i+11)+backCarry u (L+3) (i+12)"));
 add("Both predecessor A phases",n.proof.includes("rcases hAZ with hLow | hHigh")&&n.proof.includes("apply q14_third_a_cancel")&&n.proof.includes("hKPred,hLow.1,hLow.2.1,hLow.2.2")&&n.proof.includes("hKPred,hHigh.1,hHigh.2.1,hHigh.2.2"));
 add("E lower from A ordinary window",n.proof.includes("have hELower : 6≤e (i+11)")&&n.proof.includes("hAc.2.1 hAc.2.2.2.2.2.1 hAMap"));
 add("E uses actual current and previous carries",n.proof.includes("growing_balance e (L+2) (i+11) he hKPos hK2 hEG")&&n.proof.includes("hKPred,hEZ,hLEK,hBEZ,Nat.add_assoc")&&n.proof.includes("q14_third_e_nine"));
 add("E9 with both reflected alternatives",M.new_output.includes("e (i+11)=9 ∧ carry e (i+12)=1 ∧ backCarry e (L+2) (i+11)=d (i+11) ∧ backCarry e (L+2) (i+12)=d (i+11)"));
 add("A2 and A11 retain phases",M.new_output.includes("(a (i+11)=2 ∧ carry a (i+12)=0 ∧ backCarry a (L+1) (i+11)=0)")&&M.new_output.includes("(a (i+11)=11 ∧ carry a (i+12)=1 ∧ backCarry a (L+1) (i+11)=1)"));
 add("Q current carry and predecessor are distinct",n.proof.includes("hKPred,hQZ,hLQK,hBQZ,Nat.add_assoc")&&n.proof.includes("q (i+11)+17+backCarry q (L+3) (i+11)")&&n.proof.includes("q14_third_q_s"));
 add("All eight preliminary DUR rows retained",D(S,"q14_third_dur").result.includes("(d=1 ∧ u=4 ∧ r=8)")&&D(S,"q14_third_dur").result.includes("(d=0 ∧ u=1 ∧ r=2)")&&D(S,"q14_third_dur").result.includes("(d=1 ∧ u=4 ∧ r=9)"));
 const expectedRows=[[0,1,3,7,14],[0,2,4,9,6],[0,2,5,11,9],[0,2,5,12,10],[1,3,6,13,11],[1,3,7,16,14],[1,4,9,9,6]];
 for(const row of expectedRows){const plain="("+["d","u","r","q","s"].map((x,j)=>x+"="+row[j]).join(" ∧ ")+")";const actual="("+["d","u","r","q","s"].map((x,j)=>x+" (i+11)="+row[j]).join(" ∧ ")+")";add("Complete correlated row "+row.join("/"),D(S,"q14_third_rows").result.includes(plain)&&M.new_output.includes(actual));}
 add("Conditional V bound preserves next bit",n.proof.includes("have hVUpperIf (hBS : backCarry s (L+4) (i+11)=1)")&&n.proof.includes("hBS hParentBound hVc.2.2.2.2.2.2.2.2"));
 add("Actual returned guard K",n.proof.includes("(by simpa only [hLSK] using hGuardK)")&&n.proof.includes("(by simpa only [hLSK,hLVK] using hGuardK)")&&M.conditional.includes("("+M.guard_K+") →")&&!n.header.includes("hGuardK"));
 add("Both S9 carry phases",M.new_output.includes("(s (i+11)=9 ∧ v (i+11)=9 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=0 ∧ backCarry s (L+4) (i+12)=0)")&&M.new_output.includes("(s (i+11)=9 ∧ v (i+11)=0 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1 ∧ backCarry s (L+4) (i+12)=1)"));
 add("S14 next V derivation",n.proof.includes("have hFourteen (hS14 : s (i+11)=14)")&&n.proof.includes("hVB.2.symm.trans hBV0")&&n.proof.includes("h14.2.2.2,hNextV0"));
 add("S6 and S11 retain exact inequality",M.new_output.includes("((s (i+11)=6 ∨ s (i+11)=11) →\n        2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2)"));
 const ld=D(get(I.refs.leading_source),"three_growing_leading_columns");
 add("Leading12 unchanged interface",ld.args.join(" ")==="f a e L hf ha he hFG hAG hEG hFA hAE"&&ld.result.includes("a 0=9")&&n.proof.includes("f a e L hf ha he hFG hAG hEG hFA hAE"));
 add("Boundary uses SAME A",n.proof.includes("(congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)")&&n.proof.includes("a (i+11)=2 ∨ a (i+11)=11")&&!n.proof.includes("hFA (i+11)"));
 add("Seven maps returned",n.proof.includes("⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩")&&M.new_output.includes("v (i+11)+10*(carry s (i+12)+backCarry s (L+4) (i+11))="));
 add("Creation counts",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===3&&Object.keys(V.pool).length===3&&V.pairs.length===2);
 for(const[sha,v]of Object.entries(V.pool))add("Creation whole "+sha,rec(v.body).computed_git_blob===sha&&same(rec(v.body),v.record));
 let stages=0,positions=0;
 for(const q of V.pairs){let b=V.pool[q.before.computed_git_blob].body,initial=b,ok=initial===""&&same(rec(b),q.before);
  for(const st of q.stages){stages++;ok=ok&&rec(b).computed_git_blob===st.before&&b===V.pool[st.before].body;for(const pos of st.positions){positions++;ok=ok&&b.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed;b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);}ok=ok&&rec(b).computed_git_blob===st.after&&b===V.pool[st.after].body;}
  const final=b;ok=ok&&same(rec(b),q.after);for(const st of [...q.stages].reverse())for(const pos of [...st.positions].reverse()){ok=ok&&b.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted;b=b.slice(0,pos.after_start)+pos.removed+b.slice(pos.after_start+pos.inserted.length);}
  add("Forward and inverse "+q.role,ok&&b===initial&&final===(q.role==="source"?S:A));
 }
 add("Stage census",stages===2&&positions===2);
 add("First pair unchanged",F.source_body===S&&F.audit_body===A&&same(F.selected.source,rec(S))&&same(F.selected.audit,rec(A))&&I.source_changes_after_first_pair===0);
 let k=0;const AT=A.replace(/^example\b/gm,()=>"theorem audit"+(k++)),aa=[0,1,2,3,4,5,6].map(j=>D(AT,"audit"+j)),fq=I.module+"."+I.endpoint,call=fq+" "+n.args.join(" ");
 const bh=["(hDT : d (i+7)=17)","(hRT : r (i+7)=8)","(hGuardT : "+M.guard+")","(hQX : q (i+8)=14)","(hGuardZ : "+M.guard_Z+")","(hGuardK : "+M.guard_K+")"];
 const heads=[n.header,...[1,2,3,4,5,6].map(j=>n.header+"\n    "+bh.slice(0,j).join("\n    "))];
 const tail=["d (i+7)=17","r (i+7)=8","("+M.guard+")","q (i+8)=14","("+M.guard_Z+")","("+M.guard_K+")"];
 const results=[n.result,...[1,2,3,4,5,6].map(j=>tail.slice(j).concat(M.new_output).join(" → "))];
 const calls=[call,...[1,2,3,4,5,6].map(j=>"("+call+").2 "+["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK"].slice(0,j).join(" "))];
 add("Full audit census",k===7&&aa.map(z=>z.args.length).join("/")==="63/64/65/66/67/68/69");
 for(let j=0;j<7;j++)add("Complete audit "+(63+j),aa[j].header===heads[j]&&aa[j].result===results[j]&&norm(aa[j].proof)==="by exact "+calls[j]);
 add("Source and imported axiom queries",A.includes("#print axioms "+fq)&&S.includes("#print axioms "+I.endpoint)&&S.includes("namespace "+I.module));
 for(const label of ["parent_author_review","parent_peer_review"]){const x=JSON.parse(get(I.refs[label]));add("Closed parent selected binding "+label,same(x.selected.source,rec(P))&&same(x.selected.audit,rec(get(I.refs.parent_audit))));}
 for(const t of M.manual_topics)add("Manual topic "+t.topic,t.anchors.every(x=>typeof x==="string"&&S.includes(x)),t.finding);
 add("Native qualification",I.native_result===null&&I.object===null&&I.observed_axioms===null&&I.ancestor_gates_replayed===0);
 return{schema:"p196-r179-q14-third-author-checks-v1",status:C.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",count:C.length,checks:C,failures:C.filter(c=>!c.pass),selected:{source:rec(S),audit:rec(A)},original_arity:63,audit_arities:[63,64,65,66,67,68,69],whole_input_bodies:Object.keys(I.pool).length,new_helpers:22,copies:11,manual_topics:M.manual_topics.length,inverse_counts:[2,2,2,3],operations:{native:0,finite_search:0,ancestor_gate:0,source_edits:0},native_result:null,object:null,observed_axioms:null,qualification:"Byte/interface, complete source and construction review only; no Lean elaboration or kernel execution. Source and imported axiom-query text has not run."};
}
