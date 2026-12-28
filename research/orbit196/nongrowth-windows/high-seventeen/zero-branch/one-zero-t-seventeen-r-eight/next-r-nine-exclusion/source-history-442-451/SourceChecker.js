function checkT17R8NoRNineSource(I,U,D){
 const C=[],add=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),key=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>key(a)===key(b),get=k=>I.pool[k].body,norm=s=>s.trim().replace(/\s+/g," ");
 for(const[sha,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole input "+sha,r.computed_git_blob===sha&&same(r,v.record));}
 const S=get(I.refs.source),A=get(I.refs.audit),P=get(I.refs.parent_source),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),F=JSON.parse(get(I.refs.first_complete));
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),up=D(get(I.refs.upstream_source),I.upstream_endpoint);
 add("Literal original63",n.header===p.header&&p.header===up.header&&n.args.length===63&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Exact header map",n.header===M.literal_header&&JSON.stringify(n.args)===JSON.stringify(M.ordered_arguments));
 add("Whole be01 first",n.result==="("+p.result+") ∧\n    ("+M.conditional+")"&&M.whole_parent_result===p.result);
 add("Complete result and proof",n.result===M.complete_result&&n.proof===M.complete_public_proof);
 add("Single exact parent call",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_application)&&norm(M.exact_parent_application)===I.parent_module+"."+I.parent_endpoint+" "+p.args.join(" "));
 add("Returned conditions",n.proof.includes("intro hDT hRT hGuardT")&&n.proof.includes("refine ⟨hWhole, ?_⟩")&&M.new_caller_hypotheses.length===0&&!n.header.includes("hGuardT")&&!n.header.includes("hDT :")&&!n.header.includes("hRT :"));
 add("No new room or guard",!n.header.includes("i+9<L")&&!n.header.includes("s (i+7)")&&!n.header.includes("s (i+8)")&&!n.header.includes("s (i+9)"));
 add("Exact import",S.match(/^import .+$/gm).join("\n")==="import "+I.parent_module&&A.startsWith("import "+I.module+"\n"));
 add("No unproved terms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A));
 add("Public solver absent",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations){const sha=c.donor.computed_git_blob||c.donor.git_blob;add("Exact donor "+c.name,S.includes(c.body)&&get(sha).includes(c.body)&&same(rec(c.body),c.record));}
 for(const h of M.new_scalar_helpers){const z=D(S,h.name);add("Exact new scalar "+h.name,z.declaration===h.body&&same(rec(h.body),h.record)&&h.assessment.length>0);add("Small scalar "+h.name,h.nat_argument_count<=5&&h.nat_arguments.length===h.nat_argument_count&&z.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" ")&&!z.header.includes("Nat → Nat"));}
 add("Private census",M.copied_declarations.length===15&&M.new_scalar_helpers.length===3&&(S.match(/^private (?:def|theorem) /gm)||[]).length===18);
 const ph=D(S,"nine_predecessor_reflected_s_incompatible"),pph=D(P,"nine_predecessor_reflected_s_incompatible");
 add("Copied private20",ph.declaration===pph.declaration&&ph.args.length===20&&!/\b(omega|aesop|unfold|native_decide)\b/.test(ph.proof));
 add("Exact whole-parent projection",n.proof.includes("(((hWhole.1.2 hDT).2 hRT).2 hGuardT)")&&n.proof.includes("⟨hXRoom,_hQT,_hST,_hVT,hSVBits,hDURQBits,_hDValues,hRows,")&&n.proof.includes("_hEAPorts,_hFOffsets,_hSVProfiles,hMaps,_hQBound,_hNine⟩"));
 for(const [name,term]of [["LRX","hDURQBits.2.2.1"],["BRX","hDURQBits.2.2.2.2.2.2"],["LQX","hDURQBits.2.2.2.1"],["LSX","hSVBits.1"],["BSX","hSVBits.2.2.2.2.1"]])add("Incoming "+name,n.proof.includes(":= "+term));
 for(const [f,w,h,room]of [["r","L+3","hr","hX3"],["q","L+3","hq","hX3"],["s","L+4","hs","hX4"]])add("SAME window "+f,n.proof.includes("column_constraints "+f+" ("+w+") (i+8) "+h+" "+room));
 add("RX9 row selection",n.proof.includes("have hQSRow := rnine_qs (d (i+8)) (u (i+8)) (r (i+8))")&&n.proof.includes("(q (i+8)) (s (i+8)) hRows hRX"));
 add("Original callback retained",!n.proof.includes("have hQS :=")&&n.proof.includes("hYPos hYRoom hRNG hQG hRQ hQS"));
 const proof=norm(n.proof);
 add("Exact R ports",proof.includes("r8_nine_back_column (carry r (i+9)) (backCarry r (L+3) (i+9)) (by simpa only [hRX] using hRc)"));
 add("Exact Q ports",proof.includes("r8_q_nine_ports (carry q (i+9)) (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9)) (by simpa only [hQSRow.1] using hQc) (by simpa only [hQSRow.1,hQSRow.2] using hMaps.2.2.2.1)"));
 add("Exact S ports",proof.includes("r8_s_nine_ports (v (i+8)) (carry s (i+9)) (backCarry s (L+4) (i+9)) (by simpa only [hQSRow.2] using hSc) (by simpa only [hQSRow.2] using hMaps.2.2.2.2)"));
 add("Exact private20 actual",proof.includes("nine_predecessor_reflected_s_incompatible r q s (L+3) (i+9) hr hq (by simpa only [Nat.add_assoc] using hs) hYPos hYRoom hRNG hQG hRQ hQS hRPorts.1 hRPorts.2 hQPorts.1 (by simpa only [hYPred] using hQSRow.1) (by simpa only [hYPred] using hQPorts.2) (by simpa only [Nat.add_assoc] using hSPorts.2.2)"));
 add("Remaining profile",M.new_output==="r (i+8)≠9 ∧ (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3) ∧\n      (d (i+8)=1 → u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9)"&&n.proof.includes("exact ⟨hNoR,rnine_remaining"));
 add("Creation2/2/2/3",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===3&&Object.keys(V.pool).length===3&&V.pairs.length===2);
 for(const[sha,v]of Object.entries(V.pool))add("Inverse body "+sha,rec(v.body).computed_git_blob===sha&&same(rec(v.body),v.record));
 let stages=0,positions=0;for(const q of V.pairs){let b=V.pool[q.before.computed_git_blob].body,initial=b,ok=initial===""&&same(rec(b),q.before);for(const st of q.stages){stages++;ok=ok&&rec(b).computed_git_blob===st.before&&b===V.pool[st.before].body;for(const pos of st.positions){positions++;ok=ok&&b.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed;b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);}ok=ok&&rec(b).computed_git_blob===st.after&&b===V.pool[st.after].body;}const final=b;ok=ok&&same(rec(b),q.after);for(const st of [...q.stages].reverse())for(const pos of [...st.positions].reverse()){ok=ok&&b.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted;b=b.slice(0,pos.after_start)+pos.removed+b.slice(pos.after_start+pos.inserted.length);}add("Forward and reverse "+q.role,ok&&b===initial&&final===(q.role==="source"?S:A));}
 add("Stage census",stages===2&&positions===2);
 add("First pair unchanged",F.source_body===S&&F.audit_body===A&&same(F.selected.source,rec(S))&&same(F.selected.audit,rec(A))&&I.source_changes_after_first_pair===0);
 let k=0;const AT=A.replace(/^example\b/gm,()=>"theorem audit"+(k++)),aa=[0,1,2,3].map(j=>D(AT,"audit"+j)),fq=I.module+"."+I.endpoint,call=fq+" "+n.args.join(" ");
 add("Audit arities63/64/65/66",k===4&&aa.map(x=>x.args.length).join("/")==="63/64/65/66");
 add("Full63",aa[0].type===n.type&&norm(aa[0].proof)===call);
 add("Full64",aa[1].header===n.header+"\n    (hDT : d (i+7)=17)"&&aa[1].result==="r (i+7)=8 → "+M.guard+" → "+M.new_output&&norm(aa[1].proof)==="("+call+").2 hDT");
 add("Full65",aa[2].header===n.header+"\n    (hDT : d (i+7)=17) (hRT : r (i+7)=8)"&&aa[2].result===M.guard+" → "+M.new_output&&norm(aa[2].proof)==="("+call+").2 hDT hRT");
 add("Full66",aa[3].header===aa[2].header+"\n    (hGuardT : "+M.guard+")"&&aa[3].result===M.new_output&&norm(aa[3].proof)==="("+call+").2 hDT hRT hGuardT");
 add("Declared axiom queries",S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+fq)&&S.includes("namespace "+I.module));
 for(const[label,ref,sr,ar]of [["parent author","parent_author_review","parent_source","parent_audit"],["parent peer","parent_peer_review","parent_source","parent_audit"],["upstream author","upstream_author_index","upstream_source","upstream_audit"],["upstream peer","upstream_peer_index","upstream_source","upstream_audit"]]){const x=JSON.parse(get(I.refs[ref]));add("Closed selected pair "+label,same(x.selected.source,rec(get(I.refs[sr])))&&same(x.selected.audit,rec(get(I.refs[ar]))));}
 add("Native status qualified",I.native_result===null&&I.object===null&&I.observed_axioms===null&&I.ancestor_gates_replayed===0);
 for(const t of M.manual_topics)add("Manual topic "+t.topic,t.anchors.every(x=>typeof x==="string"&&S.includes(x)),t.finding);
 return{schema:"p196-original63-t17-r8-no-r-nine-source-checks-v1",status:C.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",count:C.length,checks:C,failures:C.filter(x=>!x.pass),selected:{source:rec(S),audit:rec(A)},original_arity:63,audit_arities:[63,64,65,66],whole_input_bodies:Object.keys(I.pool).length,copied_declarations:15,new_scalar_helpers:3,max_scalar_nat_arity:5,copied_profile_helper_arity:20,manual_topics:M.manual_topics.length,inverse_counts:[2,2,2,3],native_result:null,object:null,observed_axioms:null,operations:{native:0,finite_search:0,parent_gate_replay:0,donor_gate_replay:0,old_gate:0,source_edits:0},qualification:"Whole-byte identity, source/interface and actual creation review only. No Lean compilation, native object or observed axioms."};
}
