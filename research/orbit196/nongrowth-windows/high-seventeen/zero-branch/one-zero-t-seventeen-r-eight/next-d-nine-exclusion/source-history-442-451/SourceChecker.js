function checkT17R8NoNineSource(I,U,D){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),id=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>id(a)===id(b),get=k=>I.pool[k].body,norm=s=>s.trim().replace(/\s+/g," ");
 for(const [sha,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole source body "+sha,r.computed_git_blob===sha&&same(r,v.record));}
 const S=get(I.refs.source),A=get(I.refs.audit),P=get(I.refs.parent_source),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),F=JSON.parse(get(I.refs.first_complete));
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),old=D(get(I.refs.upstream_source),I.upstream_endpoint);
 add("Literal original63 interface",n.header===p.header&&p.header===old.header&&n.args.length===63&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Exact original63 map",n.header===M.literal_header&&JSON.stringify(n.args)===JSON.stringify(M.ordered_arguments));
 add("Whole supplier first",n.result==="("+p.result+") ∧\n    ("+M.conditional+")"&&M.whole_parent_result===p.result);
 add("Complete public result and proof",M.complete_result===n.result&&M.complete_public_proof===n.proof);
 add("One full original63 parent call",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_application)&&norm(M.exact_parent_application)===I.parent_module+"."+I.parent_endpoint+" "+p.args.join(" "));
 add("Three conditions remain returned",n.proof.includes("intro hDT hRT hGuardT")&&n.proof.includes("refine ⟨hWhole, ?_⟩")&&!n.header.includes("hGuardT")&&!n.header.includes("hDT :")&&!n.header.includes("hRT :")&&M.new_caller_hypotheses.length===0);
 add("No added Y room or guard",!n.header.includes("i+9<L")&&!n.header.includes("s (i+7)")&&!n.header.includes("s (i+8)")&&!n.header.includes("s (i+9)"));
 add("Only exact parent import",S.match(/^import .+$/gm).join("\n")==="import "+I.parent_module&&A.startsWith("import "+I.module+"\n"));
 add("No placeholders or new axiom",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A));
 add("No public arithmetic solver",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations){const sha=c.donor.computed_git_blob||c.donor.git_blob;add("Literal copied "+c.name,S.includes(c.body)&&get(sha).includes(c.body)&&same(rec(c.body),c.record));}
 for(const h of M.new_scalar_helpers){const z=D(S,h.name);add("Exact scalar helper "+h.name,S.includes(h.body)&&same(rec(h.body),h.record)&&h.assessment.length>0);add("Small scalar arity "+h.name,h.nat_argument_count<=5&&h.nat_arguments.length===h.nat_argument_count&&z.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" ")&&!z.header.includes("Nat → Nat"));}
 const h=M.new_profile_helper,z=D(S,h.name);
 add("Exact private profile composition",z.declaration===h.body&&same(rec(h.body),h.record)&&z.args.length===20&&JSON.stringify(z.args)===JSON.stringify(h.ordered_arguments));
 add("Profile proof has no arithmetic solver",!/\b(omega|aesop|unfold|native_decide)\b/.test(z.proof));
 add("Private declaration census",M.copied_declarations.length===9&&M.new_scalar_helpers.length===3&&(S.match(/^private (?:def|theorem) /gm)||[]).length===13);
 add("Fourteen common projections",n.proof.includes("⟨hXRoom,_hQT,_hST,_hVT,_hSVBits,_hDURQBits,hDValues,_hRows,")&&n.proof.includes("_hEAPorts,_hFOffsets,_hSVProfiles,_hMaps,_hQBound,hNine⟩"));
 add("Ten D9 ports",n.proof.includes("⟨_hUX,_hRX,hQX,_hSX,_hVX,hLRY,hBRY,hLQY,hBQX,hBSY⟩"));
 add("Same profile and width application",n.proof.includes("r q s (L+3) (i+9) hr hq")&&n.proof.includes("hYPos hYRoom hRNG hQG hRQ hQS")&&n.proof.includes("hLRY hBRY hLQY"));
 add("Source cases retain D4",M.new_output==="d (i+8)≠9 ∧\n      (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4)"&&n.proof.includes("exact Or.inr (Or.inr (Or.inr hFour))"));
 add("Actual construction2/4/4/6",V.counts.pairs===2&&V.counts.stages===4&&V.counts.positions===4&&V.counts.pooled_bodies===6&&Object.keys(V.pool).length===6&&V.pairs.length===2);
 for(const [sha,v]of Object.entries(V.pool))add("Inverse whole body "+sha,rec(v.body).computed_git_blob===sha&&same(rec(v.body),v.record));
 let stages=0,positions=0;
 for(const q of V.pairs){let b=V.pool[q.before.computed_git_blob].body,initial=b,ok=same(rec(b),q.before);for(const st of q.stages){stages++;ok=ok&&rec(b).computed_git_blob===st.before&&b===V.pool[st.before].body;for(const pos of st.positions){positions++;ok=ok&&b.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed;b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);}ok=ok&&rec(b).computed_git_blob===st.after&&b===V.pool[st.after].body;}const final=b;ok=ok&&same(rec(b),q.after);for(const st of [...q.stages].reverse())for(const pos of [...st.positions].reverse()){ok=ok&&b.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted;b=b.slice(0,pos.after_start)+pos.removed+b.slice(pos.after_start+pos.inserted.length);}add("Actual forward and reverse "+q.role,ok&&b===initial&&final===(q.role==="source"?S:A));}
 add("Actual stage and position census",stages===4&&positions===4);
 add("Partial preimage is actual saved source",V.pool[V.pairs[0].before.computed_git_blob].body===get(I.refs.partial_source)&&V.pairs[0].before.computed_git_blob===F.preimage.source.computed_git_blob);
 add("First complete selected unchanged",F.source_body===S&&F.audit_body===A&&same(F.source,rec(S))&&same(F.audit,rec(A))&&I.source_changes_after_first_pair===0);
 let k=0;const AT=A.replace(/^example\b/gm,()=>"theorem audit"+(k++)),aa=[0,1,2,3].map(j=>D(AT,"audit"+j)),fq=I.module+"."+I.endpoint,call=fq+" "+n.args.join(" ");
 add("Full63/64/65/66 audit count",k===4&&aa.map(x=>x.args.length).join("/")==="63/64/65/66");
 add("Full63 complete type and call",aa[0].type===n.type&&norm(aa[0].proof)===call);
 add("Full64 returned R and guard",aa[1].header===n.header+"\n    (hDT : d (i+7)=17)"&&aa[1].result==="r (i+7)=8 → "+M.guard+" → "+M.new_output&&norm(aa[1].proof)==="("+call+").2 hDT");
 add("Full65 returned guard",aa[2].header===n.header+"\n    (hDT : d (i+7)=17) (hRT : r (i+7)=8)"&&aa[2].result===M.guard+" → "+M.new_output&&norm(aa[2].proof)==="("+call+").2 hDT hRT");
 add("Full66 exact conclusion",aa[3].header===aa[2].header+"\n    (hGuardT : "+M.guard+")"&&aa[3].result===M.new_output&&norm(aa[3].proof)==="("+call+").2 hDT hRT hGuardT");
 add("Source and imported axiom queries",S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+fq)&&S.includes("namespace "+I.module));
 const UP=JSON.parse(get(I.refs.upstream_peer)),CP=JSON.parse(get(I.refs.copy_peer)),DP=JSON.parse(get(I.refs.lower_peer));
 add("Closed upstream selected pair",same(UP.selected.source,rec(get(I.refs.upstream_source)))&&same(UP.selected.audit,rec(get(I.refs.upstream_audit))));
 add("Closed copied-adapter selected source",same(CP.selected.source,rec(get(I.refs.copy_source))));
 add("Closed lower-bound donor source",same(DP.selected.source,rec(get(I.refs.lower_source))));
 add("Pending immediate parent is qualified",I.immediate_parent_verification==="SOURCE_ONLY_FIRST_PAIR_PENDING_AUTHOR_AND_PEER"&&I.native_result===null&&I.observed_axioms===null);
 for(const t of M.manual_topics)add("Manual topic "+t.topic,t.anchors.every(x=>S.includes(x)),t.finding);
 return {schema:"p196-original63-t17-r8-no-nine-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",count:checks.length,checks,failures:checks.filter(x=>!x.pass),selected:{source:rec(S),audit:rec(A)},original_arity:63,audit_arities:[63,64,65,66],whole_input_bodies:Object.keys(I.pool).length,copied_declarations:9,new_scalar_helpers:3,max_scalar_nat_arity:5,new_profile_helper_arity:20,manual_topics:M.manual_topics.length,inverse_counts:[2,4,4,6],native_result:null,object:null,observed_axioms:null,operations:{native:0,finite_search:0,parent_gate_replay:0,donor_gate_replay:0,old_gate:0,source_edits:0},qualification:"Whole-byte identity, literal interface, complete construction reversal and manually assessed symbolic source only. No Lean compilation, native object or measured axiom result."};
}
