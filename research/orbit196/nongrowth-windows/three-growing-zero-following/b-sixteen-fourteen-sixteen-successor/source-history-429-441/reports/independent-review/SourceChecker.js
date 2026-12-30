function checkDH16Peer(I,U,D){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),id=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/"),same=(a,b)=>id(a)===id(b);
 const X=JSON.parse(I.author_input.body),M=JSON.parse(X.operand_map.body),V=JSON.parse(X.inverse.body),A=JSON.parse(I.author_index.body),C=JSON.parse(I.author_checks.body),H=JSON.parse(X.history.body);
 const S=X.source.body,T=X.audit.body,P=X.dependency_pool[M.parent.source].body;
 for(const [sha,v]of Object.entries(X.dependency_pool))add("Whole dependency body "+sha,rec(v.body).computed_git_blob===sha&&same(rec(v.body),v.record));
 for(const [name,v]of Object.entries({author_input:I.author_input,author_index:I.author_index,author_review:I.author_review,author_checks:I.author_checks,source:X.source,audit:X.audit,inverse:X.inverse,map:X.operand_map,history:X.history,paused:X.paused_work}))add("Whole "+name+" identity",same(rec(v.body),v.record));
 const n=D(S,I.endpoint),p=D(P,"three_growing_zero_following_b_sixteen_fourteen_next");
 add("Original60 literal header",n.header===p.header&&n.args.length===60&&JSON.stringify(n.args)===JSON.stringify(p.args));
 add("Original60 map literal",n.header===M.original60.header&&JSON.stringify(n.args)===JSON.stringify(M.original60.ordered_arguments));
 add("Whole parent literal first conjunct",n.result==="("+p.result+") ∧\n    (d (i+4)=16 →\n    "+M.new_result+")"&&M.original60.complete_parent_result===p.result);
 add("Saved full interface result",X.interface.result===n.result&&X.interface.header===n.header&&X.interface.tail===M.new_result);
 const fq="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext.three_growing_zero_following_b_sixteen_fourteen_next",norm=s=>s.trim().replace(/\s+/g," ");
 const parentBlock=n.proof.slice(n.proof.indexOf(fq)+fq.length,n.proof.indexOf("refine ⟨hWhole, ?_⟩"));
 add("One complete same60 parent application",n.proof.split(fq).length===2&&norm(parentBlock)===n.args.join(" "));
 add("Parent retained before returned inlet",n.proof.indexOf("refine ⟨hWhole, ?_⟩")<n.proof.indexOf("intro hDH"));
 add("No caller room or guard additions",M.new_guard_hypotheses===0&&M.new_room_hypotheses===0&&!n.header.includes("hGuardH")&&!n.header.includes("i+5<L")&&!n.header.includes("d (i+4)=16"));
 const lead=M.leading.callee;const leadBlock=n.proof.slice(n.proof.indexOf(lead)+lead.length,n.proof.indexOf("have hKNotLast"));
 add("Exact reused leading12 operands",norm(leadBlock)===M.leading.ordered_arguments.join(" ")&&M.leading.ordered_arguments.length===12);
 const LP=X.dependency_pool[M.leading.source].body,ld=D(LP,"three_growing_leading_columns");
 add("Leading12 ordered header and A0 projection",ld.args.length===12&&JSON.stringify(ld.args)===JSON.stringify(M.leading.ordered_arguments)&&ld.result.includes("a 0=9")&&n.proof.includes("hLeading.2.1"));
 add("Strict room before F map",n.proof.indexOf("have hKR : i+5<L")<n.proof.indexOf("growing_balance f L (i+5)")&&n.proof.includes("small_boundary_contradiction"));
 add("Only intended imports",S.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext\nimport P196.Direct196Nongrowth.GrowingLeadingColumns");
 add("No placeholder or new axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S+T));
 add("No public arithmetic solver",!/\b(omega|aesop|native_decide|unfold)\b/.test(n.proof));
 for(const d of M.copied_declarations){const sha=d.donor.computed_git_blob||d.donor.git_blob;add("Literal copied declaration "+d.name,S.includes(d.body)&&X.dependency_pool[sha].body.includes(d.body)&&same(rec(d.body),d.record));}
 for(const h of M.new_helper_assessments){
  const v=D(S,h.name),own=I.helper_findings.find(x=>x.name===h.name);
  add("Exact new helper "+h.name,S.includes(h.body)&&same(rec(h.body),h.record)&&!!own&&own.status==="SYMBOLIC_REVIEW_PASS_NATIVE_UNRUN");
  add("Small helper arity "+h.name,h.nat_argument_count===h.nat_arguments.length&&h.nat_argument_count<=5&&!v.header.includes("Nat → Nat")&&v.args.slice(0,h.nat_argument_count).join(" ")===h.nat_arguments.join(" "));
 }
 add("Private declaration census",M.new_helper_assessments.length===37&&M.copied_declarations.length===9&&(S.match(/^private (?:def|theorem) /gm)||[]).length===46);
 add("Creation inverse exact counts",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.pairs.length===2);
 for(const pair of V.pairs){
  const before=pair.before.computed_git_blob||pair.before.git_blob,after=pair.after.computed_git_blob||pair.after.git_blob;
  let b=V.pool[before].body,ok=same(rec(b),pair.before);const initial=b;
  for(const st of pair.stages){ok=ok&&rec(b).computed_git_blob===st.before;for(const pos of st.positions){ok=ok&&b.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed;b=b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length);}ok=ok&&rec(b).computed_git_blob===st.after;}
  const final=b;ok=ok&&b===V.pool[after].body&&same(rec(b),pair.after);
  for(const st of [...pair.stages].reverse())for(const pos of [...st.positions].reverse()){ok=ok&&b.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted;b=b.slice(0,pos.after_start)+pos.removed+b.slice(pos.after_start+pos.inserted.length);}
  add("Bidirectional creation "+pair.role,ok&&b===initial&&final===(pair.role==="source"?S:T));
 }
 let k=0;const TT=T.replace(/^example\b/gm,()=> "theorem imported"+(k++));const ex=[0,1,2].map(j=>D(TT,"imported"+j));
 add("Three complete imported audits",k===3&&ex.map(x=>x.args.length).join("/")=="60/61/62");
 add("Imported60 literal full type",ex[0].type===n.type&&norm(ex[0].proof)===I.module+"."+I.endpoint+" "+n.args.join(" "));
 add("Imported61 literal returned DH16 type",ex[1].header===n.header+"\n    (hDH : d (i+4)=16)"&&ex[1].result===M.new_result&&norm(ex[1].proof)==="("+I.module+"."+I.endpoint+" "+n.args.join(" ")+").2 hDH");
 add("Imported62 literal guard type",ex[2].args.join(" ")===[...n.args,"hDH","hGuardH"].join(" ")&&ex[2].header===ex[1].header+"\n    (hGuardH : "+X.interface.guard_input+")"&&ex[2].result===X.interface.guard_output);
 add("Imported62 complete application and11-field projection",ex[2].proof.includes("rcases h.2 hDH with ⟨_,_,_,_,_,_,_,_,_,_,hGuard⟩")&&ex[2].proof.includes("exact hGuard hGuardH")&&norm(ex[2].proof).includes("have h := "+I.module+"."+I.endpoint+" "+n.args.join(" ")));
 add("Source and audit axiom query only",S.includes("#print axioms "+I.endpoint)&&T.includes("#print axioms "+I.module+"."+I.endpoint));
 add("Selected source unchanged and native pending",same(A.selected.source,rec(S))&&same(A.selected.audit,rec(T))&&A.selected_source_changes===0&&A.native_result===null&&A.independent_review===null);
 add("Author169 first pass preserved without replay",C.checks.length===169&&C.checks.every(x=>x.pass)&&C.failed.length===0&&C.source_comparison_invocations===1&&C.native_invocations===0);
 add("Historical scope distinguished",H.original_paused_lean_pair===null&&H.strengthened_target.original_caller===60&&H.metadata_correction.selected_source_changed===false&&H.metadata_correction.source_checker_invocations_before_correction===0&&I.scope_qualification.includes("historical"));
 for(const t of I.manual_topics)add("Manual source inlet: "+t.topic,t.anchors.every(a=>S.includes(a)),t.finding);
 return{schema:"p196-root179-dh16-successor-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",checks,count:checks.length,failures:checks.filter(x=>!x.pass),selected:{source:rec(S),audit:rec(T)},audit_arities:[60,61,62],whole_parent:true,new_helpers:37,copied_declarations:9,manual_topics:I.manual_topics.length,operations:{native:0,author_checker_replay:0,parent_replay:0,finite_search:0,source_edits:0},qualification:"Independent structural and symbolic source review; not Lean elaboration or kernel acceptance."};
}