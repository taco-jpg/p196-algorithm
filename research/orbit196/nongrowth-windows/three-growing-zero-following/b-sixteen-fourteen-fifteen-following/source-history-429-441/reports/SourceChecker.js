function checkDH15KFlowSource(I,U,D){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),id=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>id(a)===id(b),get=k=>I.pool[k].body;
 for(const [sha,v]of Object.entries(I.pool)){const r=rec(v.body);add("Whole body "+sha,r.computed_git_blob===sha&&same(r,v.record));}
 const S=get(I.refs.source),T=get(I.refs.audit),P=get(I.refs.parent_source),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),F=JSON.parse(get(I.refs.first_complete));
 const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),norm=s=>s.trim().replace(/\s+/g," ");
 add("Literal original60 caller",n.header===p.header&&n.args.length===60&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Map exact original60",n.header===M.literal_header&&JSON.stringify(n.args)===JSON.stringify(M.ordered_arguments));
 add("Whole parent exact first conjunct",n.result==="("+p.result+") ∧\n    (d (i+4)=15 →\n    "+M.guard+" →\n    "+M.new_output+")"&&M.whole_parent_result===p.result);
 add("Whole selected result and proof saved",M.complete_result===n.result&&n.proof.replace(/^by\s*\n/,"").trim()===M.complete_public_proof.trim());
 add("One complete parent call",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&n.proof.includes(M.exact_parent_application)&&norm(M.exact_parent_application)===I.parent_module+"."+I.parent_endpoint+" "+p.args.join(" "));
 add("No new caller guard or room",M.new_caller_hypotheses.length===0&&!n.header.includes("hGuardH")&&!n.header.includes("d (i+4)=15")&&!n.header.includes("i+5<L"));
 add("Explicit returned inlets",n.proof.includes("refine ⟨hWhole, ?_⟩")&&n.proof.includes("intro hDH hGuardH")&&n.result.includes("d (i+4)=15 →"));
 add("Only parent imported",S.match(/^import .+$/gm).join("\n")==="import "+I.parent_module&&T.startsWith("import "+I.module+"\n"));
 add("No placeholder or new axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S+T));
 add("Public proof has no arithmetic solver",!/\b(omega|aesop|unfold|native_decide)\b/.test(n.proof));
 for(const c of M.copied_declarations){const sha=c.donor.computed_git_blob||c.donor.git_blob;add("Literal copied "+c.name,S.includes(c.body)&&get(sha).includes(c.body)&&same(rec(c.body),c.record));}
 for(const h of M.new_helpers){const z=D(S,h.name);add("New helper exact "+h.name,S.includes(h.body)&&same(rec(h.body),h.record)&&h.assessment.length>0);add("Helper arity "+h.name,h.nat_argument_count<=5&&h.nat_arguments.length===h.nat_argument_count&&z.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" ")&&!z.header.includes("Nat → Nat"));}
 add("Private declaration census",M.copied_declarations.length===10&&M.new_helpers.length===14&&(S.match(/^private (?:def|theorem) /gm)||[]).length===24);
 add("Creation counts2/2/2",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.pairs.length===2);
 for(const q of V.pairs){let b=V.pool[q.before.computed_git_blob].body,initial=b,ok=same(rec(b),q.before);for(const st of q.stages){ok=ok&&rec(b).computed_git_blob===st.before;for(const pos of st.positions){ok=ok&&b.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed;b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);}ok=ok&&rec(b).computed_git_blob===st.after;}const final=b;ok=ok&&same(rec(b),q.after)&&b===V.pool[q.after.computed_git_blob].body;for(const st of [...q.stages].reverse())for(const pos of [...st.positions].reverse()){ok=ok&&b.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted;b=b.slice(0,pos.after_start)+pos.removed+b.slice(pos.after_start+pos.inserted.length);}add("Complete forward/reverse "+q.role,ok&&b===initial&&final===(q.role==="source"?S:T));}
 add("First pair remains selected",F.source_body===S&&F.audit_body===T&&same(F.selected.source,rec(S))&&same(F.selected.audit,rec(T))&&I.source_changes_after_first_pair===0);
 let k=0;const A=T.replace(/^example\b/gm,()=>"theorem audit"+(k++));const a=[0,1,2].map(j=>D(A,"audit"+j)),fq=I.module+"."+I.endpoint,call=fq+" "+n.args.join(" ");
 add("Full audit arities",k===3&&a.map(x=>x.args.length).join("/")==="60/61/62");
 add("Full60 same type and application",a[0].type===n.type&&norm(a[0].proof)===call);
 add("Full61 keeps guard returned",a[1].header===n.header+"\n    (hDH : d (i+4)=15)"&&a[1].result===M.guard+" →\n    "+M.new_output&&norm(a[1].proof)==="("+call+").2 hDH");
 add("Full62 exact guard and output",a[2].header===a[1].header+"\n    (hGuardH : "+M.guard+")"&&a[2].result===M.new_output&&norm(a[2].proof)==="("+call+").2 hDH hGuardH");
 add("Axiom queries present",S.includes("#print axioms "+I.endpoint)&&T.includes("#print axioms "+fq));
 const PA=JSON.parse(get(I.refs.parent_author)),PP=JSON.parse(get(I.refs.parent_peer));
 add("Closed parent author/peer exact selected identity",same(PA.selected.source,rec(P))&&same(PP.selected.source,rec(P))&&same(PP.selected.audit,PA.selected.audit));
 const DP=JSON.parse(get(I.refs.helper_donor_peer));
 add("Closed donor peer exact source",same(DP.selected.source,rec(get(I.refs.helper_donor_source)))&&DP.comparison_count===220&&DP.first_invocation_pass===true);
 for(const t of M.manual_topics)add("Manual inlet "+t.topic,t.anchors.every(x=>S.includes(x)),t.finding);
 return{schema:"p196-root179-dh15-kflow-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",checks,count:checks.length,failures:checks.filter(x=>!x.pass),selected:{source:rec(S),audit:rec(T)},audit_arities:[60,61,62],whole_input_bodies:Object.keys(I.pool).length,helper_count:14,max_helper_nat_arity:5,copied_declarations:10,manual_topics:M.manual_topics.length,operations:{native:0,finite_search:0,parent_replay:0,closed_source_checker_replay:0,source_edits:0},qualification:"Byte, literal-interface, construction-inverse and symbolic source checks only. No Lean elaboration, native result, object or axiom audit has been produced."};
}