function checkQ14SecondSource179(I,U,D){
 const C=[],add=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),key=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>key(a)===key(b),get=k=>I.pool[k].body,norm=s=>s.trim().replace(/\s+/g," ");
 for(const[sha,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole input "+sha,r.computed_git_blob===sha&&same(r,v.record));}
 const S=get(I.refs.source),A=get(I.refs.audit),P=get(I.refs.parent_source),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),F=JSON.parse(get(I.refs.first_complete));
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),up=D(get(I.refs.upstream_source),I.upstream_endpoint);
 add("Literal original63",n.header===p.header&&p.header===up.header&&n.args.length===63&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Exact header map",n.header===M.literal_header&&JSON.stringify(n.args)===JSON.stringify(M.ordered_arguments));
 add("Entire Q14 first",n.result==="("+p.result+") ∧\n    ("+M.conditional+")"&&M.whole_parent_result===p.result);
 add("Complete result and proof",n.result===M.complete_result&&n.proof===M.complete_public_proof);
 add("Single exact parent call",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_application)&&norm(M.exact_parent_application)===I.parent_module+"."+I.parent_endpoint+" "+p.args.join(" "));
 add("Returned conditions",n.proof.includes("intro hDT hRT hGuardT hQX hGuardZ")&&n.proof.includes("refine ⟨hWhole, ?_⟩")&&M.new_caller_hypotheses.length===0&&!n.header.includes("hGuardT")&&!n.header.includes("hDT :")&&!n.header.includes("hQX :"));
 add("No new room or guard caller",!n.header.includes("i+9<L")&&!n.header.includes("s (i+7)")&&!n.header.includes("s (i+8)")&&!n.header.includes("s (i+9)"));
 add("Exact imports",S.match(/^import .+$/gm).join("\n")==="import "+I.parent_module+"\nimport P196.Direct196Nongrowth.GrowingLeadingColumns"&&A.startsWith("import "+I.module+"\n"));
 add("No unproved terms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A));
 add("Public solver absent",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations){const sha=c.donor.computed_git_blob||c.donor.git_blob;add("Literal donor "+c.name,S.includes(c.body)&&get(sha).includes(c.body)&&same(rec(c.body),c.record));}
 for(const h of M.new_scalar_helpers){const z=D(S,h.name);add("Exact helper "+h.name,z.declaration===h.body&&same(rec(h.body),h.record)&&h.assessment.length>0);add("Small scalar "+h.name,h.nat_argument_count<=5&&h.nat_arguments.length===h.nat_argument_count&&z.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" ")&&!z.header.includes("Nat → Nat"));}
 add("Private census",M.copied_declarations.length===10&&M.new_scalar_helpers.length===19&&(S.match(/^private (?:def|theorem) /gm)||[]).length===29);

 add("Exact parent projection",n.proof.includes("have hProfile := hWhole.2 hDT hRT hGuardT hQX")&&n.proof.includes("⟨hLDZ,hBDZ,hLUZ,hBUZ,hLRZ,hBRZ,hLQZ,hLSZ,hLEZ,hBEY⟩")&&n.proof.includes("⟨_hBDY,_hBUY,_hBRY,hBQY,_hBSY,hBVY⟩"));
 add("Correct E current and preceding ports",n.proof.includes("growing_balance e (L+2) (i+10) he hZPos hZ2 hEG")&&n.proof.includes("hZPred,hEY,hLEZ,hBEY,Nat.add_zero,Nat.add_assoc"));
 add("D lower and U reflected upper",n.proof.includes("have hDLower : 8≤d (i+10)")&&n.proof.includes("hEc.2.2.2.2.2.1")&&n.proof.includes("have hUUpper : u (i+10)≤9")&&n.proof.includes("hUc.2.2.2.2.2.2.2.2"));
 add("Both A predecessor alternatives",n.proof.includes("rcases hAY with hLow | hHigh")&&n.proof.includes("apply q14_second_a_cancel")&&n.proof.includes("q14_second_e_lower")&&n.proof.includes("q14_second_e_ten"));
 add("Actual current Q carry",n.proof.includes("hZPred,hQY,hLQZ,hBQY,Nat.add_assoc")&&n.proof.includes("q (i+10)+19+backCarry q (L+3) (i+10)"));
 add("Actual returned guard Z",n.proof.includes("(by simpa only [hLSZ] using hGuardZ)")&&n.proof.includes("(by simpa only [hS16,hLSZ,hLVZ] using hGuardZ)")&&M.conditional.includes("("+M.guard_Z+") →")&&!n.header.includes("hGuardZ"));
 add("Inherited V value is refined by current S back",n.proof.includes("have hVY10 : v (i+9)=10")&&n.proof.includes("simpa only [hSVZ.2.1] using hVY")&&n.proof.includes("column_constraints v (L+4) (i+9) hv hY4"));
 const ld=D(get(I.refs.leading_source),"three_growing_leading_columns");
 add("Existing leading12 interface",ld.args.join(" ")==="f a e L hf ha he hFG hAG hEG hFA hAE"&&ld.result.includes("a 0=9")&&n.proof.includes("f a e L hf ha he hFG hAG hEG hFA hAE"));
 add("Boundary uses SAME A",n.proof.includes("(congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)")&&n.proof.includes("a (i+10)=7 ∨ a (i+10)=16")&&!n.proof.includes("hFA (i+10)"));
 add("Future reflected bits retained",M.new_output.includes("v (i+10)=13+backCarry s (L+4) (i+11)")&&M.new_output.includes("2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2")&&!M.new_output.includes("backCarry s (L+4) (i+11)=0")&&!M.new_output.includes("backCarry v (L+4) (i+11)=0"));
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

 let k=0;const AT=A.replace(/^example\b/gm,()=>"theorem audit"+(k++)),aa=[0,1,2,3,4,5].map(j=>D(AT,"audit"+j)),fq=I.module+"."+I.endpoint,call=fq+" "+n.args.join(" ");
 const bh=["(hDT : d (i+7)=17)","(hRT : r (i+7)=8)","(hGuardT : "+M.guard+")","(hQX : q (i+8)=14)","(hGuardZ : "+M.guard_Z+")"];
 const heads=[n.header,...[1,2,3,4,5].map(j=>n.header+"\n    "+bh.slice(0,j).join("\n    "))];
 const results=[n.result,"r (i+7)=8 → ("+M.guard+") → q (i+8)=14 → ("+M.guard_Z+") → "+M.new_output,"("+M.guard+") → q (i+8)=14 → ("+M.guard_Z+") → "+M.new_output,"q (i+8)=14 → ("+M.guard_Z+") → "+M.new_output,"("+M.guard_Z+") → "+M.new_output,M.new_output];
 const calls=[call,...[1,2,3,4,5].map(j=>"("+call+").2 "+["hDT","hRT","hGuardT","hQX","hGuardZ"].slice(0,j).join(" "))];
 add("Full audit census",k===6&&aa.map(z=>z.args.length).join("/")==="63/64/65/66/67/68");
 for(let j=0;j<6;j++)add("Complete audit "+(63+j),aa[j].header===heads[j]&&aa[j].result===results[j]&&norm(aa[j].proof)===calls[j]);
 add("Source and imported axiom queries",A.includes("#print axioms "+fq)&&S.includes("#print axioms "+I.endpoint)&&S.includes("namespace "+I.module));
 for(const label of ["parent_author_review","parent_peer_review"]){const x=JSON.parse(get(I.refs[label]));add("Closed parent selected binding "+label,same(x.selected.source,rec(P))&&same(x.selected.audit,rec(get(I.refs.parent_audit))))}
 for(const t of M.manual_topics)add("Manual topic "+t.topic,t.anchors.every(x=>typeof x==="string"&&S.includes(x)),t.finding);
 add("Native qualification",I.native_result===null&&I.object===null&&I.observed_axioms===null&&I.ancestor_gates_replayed===0);
 return{schema:"p196-r179-q14-second-author-checks-v1",status:C.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",count:C.length,checks:C,failures:C.filter(c=>!c.pass),selected:{source:rec(S),audit:rec(A)},original_arity:63,audit_arities:[63,64,65,66,67,68],whole_input_bodies:Object.keys(I.pool).length,new_helpers:19,copies:10,manual_topics:M.manual_topics.length,inverse_counts:[2,2,2,3],operations:{native:0,finite_search:0,ancestor_gate:0,source_edits:0},native_result:null,object:null,observed_axioms:null,qualification:"Byte/interface, complete source and creation review only; no Lean elaboration or kernel execution. Source and imported axiom-query text has not run."};
}
