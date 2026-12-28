function reviewQX16Source437(I,U){
 const checks=[];
 const C=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const rec=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const sameRec=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const checkBody=(name,w)=>{let r;try{r=rec(w);C(name,sameRec(r,w.record),r);}catch(e){C(name,false,String(e));}return r;};
 for(const [k,w]of Object.entries(I.author_package))checkBody("whole-author-"+k,w);
 for(const [k,w]of Object.entries(I.tools))checkBody("whole-review-tool-"+k,w);
 C("utility-exact-pin",I.tools.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const A=JSON.parse(I.author_package.input.body),idx=JSON.parse(I.author_package.index.body),ar=JSON.parse(I.author_package.review.body),ac=JSON.parse(I.author_package.checks.body),ai=JSON.parse(I.author_package.intent.body);
 for(const [sha,w]of Object.entries(A.pool)){const r=checkBody("pool-"+sha,w);C("pool-key-"+sha,!!r&&r.computed_git_blob===sha);}
 C("whole-pool98",Object.keys(A.pool).length===98&&A.whole_body_count===98);
 const get=k=>A.pool[A.roles[k]],parse=k=>JSON.parse(get(k).body);
 for(const [k,sha]of Object.entries(A.roles))C("declared-role-"+k,!!A.pool[sha]&&A.pool[sha].record.computed_git_blob===sha);
 const src=get("source"),aud=get("audit"),parent=get("parent_source"),map=parse("map"),inv=parse("inverse"),hist=parse("history"),ch=parse("checker_preparation_history");
 C("selected-source-pin",src.record.computed_git_blob==="cca26a7353e3a39979c17f6c5a93ea8585cbc731");
 C("selected-audit-pin",aud.record.computed_git_blob==="7dc91438903b4b4c6c0dcf14234b14a2cf0d1eb9");
 const D=Function("return ("+I.tools.declaration.body+")")(),span=Function("return ("+I.tools.span.body+")")(),X=Function("return ("+I.tools.lexical.body+")")()();
 const canon=x=>X.strip(x).replace(/\s+/g,""),eq=(a,b)=>canon(a)===canon(b);
 const project=(s,path)=>{for(const bit of path.split(".").filter(Boolean)){const a=X.split(X.strip(s),"∧");if(a.length<2)throw Error("projection "+path);s=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return s;};
 const apply=s=>X.split(X.strip(s),"→").slice(1).join(" → ");
 const d=D(src.body,A.endpoint),p=D(parent.body,A.parent_endpoint);
 C("original63",d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(p.args));
 C("original-header-whole",eq(d.header,p.header),{literal_equal:d.header===p.header});
 const top=X.split(X.strip(d.result),"∧");
 C("public-two-conjuncts",top.length===2);
 C("whole-parent-first",eq(top[0],p.result));
 const arrows=X.split(X.strip(top[1]),"→");
 C("four-returned-inlets",arrows.length===5);
 const conditions=[
 "d (i+7)=17","r (i+7)=8",
 "_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))",
 "q (i+8)=16"];
 conditions.forEach((v,n)=>C("returned-inlet-"+n,eq(arrows[n],v)));
 C("map-original-header",eq(map.original_header,d.header)&&JSON.stringify(map.ordered_original_arguments)===JSON.stringify(d.args));
 C("map-whole-result-proof",map.selected_public_result===d.result&&map.exact_public_proof.replace(/^by\s+/,"")===d.proof);
 C("map-retained-parent",eq(map.whole_parent_result,p.result));
 C("map-new-condition",eq(map.exact_new_conditional,top[1]));
 const profiles=X.split(X.strip(arrows[4]),"∧");
 const expectedProfiles=I.expected_profile_conjuncts;
 C("eleven-profile-conjuncts",profiles.length===11&&expectedProfiles.length===11);
 expectedProfiles.forEach((v,n)=>C("profile-"+n,eq(profiles[n],v)));
 C("no-added-caller",A.scope.new_caller_premises.length===0&&!d.header.includes("hGuardY")&&!d.header.includes("i+9"));
 C("Y-boundary-retained",eq(profiles[0],"i+9≤L")&&!/i\s*\+\s*9\s*<\s*L(?!\s*\+)/.test(arrows[4]));
 const parentCallee=A.parent_module+"."+A.parent_endpoint;
 const parentCall=d.proof.split(parentCallee);
 C("one-parent-call",parentCall.length===2);
 const callArgs=parentCall[1].split("refine")[0].trim().split(/\s+/);
 C("parent-call63",JSON.stringify(callArgs)===JSON.stringify(d.args));
 C("whole-parent-returned",d.proof.includes("refine ⟨hWhole, ?_⟩"));
 C("source-one-import",(src.body.match(/^import /gm)||[]).length===1&&src.body.startsWith("import "+A.parent_module+"\n"));
 C("public-solver-zero",!/\b(omega|decide|native_decide|simp_all|aesop)\b/.test(d.proof));
 C("no-proof-placeholder",!/\b(sorry|admit|unsafe)\b/.test(src.body)&&!/^axiom\b/m.test(src.body));
 C("pending-source-options",src.body.includes("SOURCE_ONLY_UNCOMPILED")&&src.body.includes("set_option autoImplicit false")&&src.body.includes("set_option Elab.async false"));
 const declNames=[...src.body.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]);
 C("declaration-census29",declNames.length===29&&map.copied_declarations.length===14&&map.new_helpers.length===14);
 for(const c of map.copied_declarations){
  const donor=A.pool[c.donor.computed_git_blob];
  C("literal-copy-"+c.name,!!donor&&span(src.body,c.name)===span(donor.body,c.name)&&span(src.body,c.name)===c.declaration);
 }
 C("manual-helper-census14",I.helper_assessments.length===14);
 for(const h of I.helper_assessments){
  const hd=D(src.body,h.name),mh=map.new_helpers.find(x=>x.name===h.name),body=span(src.body,h.name);
  C("helper-complete-"+h.name,body===h.body&&sameRec(rec(h),h.record)&&!!mh&&body===mh.declaration);
  C("helper-statement-"+h.name,hd.header===h.header&&hd.result===h.result&&hd.proof===h.proof&&h.assessment.length>0);
 }
 C("max-five-Nat-values",Math.max(...map.new_helpers.map(x=>x.nat_values))===5);
 const common=apply(project(apply(project(apply(project(p.result,"1.1.1.2")),"2")),"2"));
 const cp=X.split(X.strip(common),"∧");
 C("parent-common14",cp.length===14);
 C("common-X-room",eq(cp[0],"i+8<L"));
 C("common-seven-inlets",eq(cp[5],"carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0 ∧ carry q (i+8)=1 ∧ backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=0 ∧ backCarry r (L+3) (i+8)=1"));
 const rowHelper=D(src.body,"q16_row");
 C("row-filter-thirteen-parent-rows",eq(rowHelper.header.slice(rowHelper.header.indexOf("(hRows :")+8,rowHelper.header.lastIndexOf(") (hQ")).replace(/\b([durqs])\b/g,"$1 (i+8)"),cp[7]));
 const upstream=apply(project(p.result,"1.1.1.1.2"));
 C("upstream-backE-X",eq(project(upstream,"2.2.2.1.2.2.2"),"backCarry e (L+2) (i+8)=1"));
 const noD=apply(apply(apply(project(p.result,"1.1.2"))));
 C("no-DX9-projection",eq(project(noD,"1"),"d (i+8)≠9"));
 C("exact-parent-projection-use",d.proof.includes("hBase.1.1.2 hDT")&&d.proof.includes("hBase.1.1.1.2 hDT")&&d.proof.includes("hBase.1.2 hDT hRT hGuardT"));
 const map5=X.split(X.strip(cp[11]),"∧");
 C("five-inherited-maps",map5.length===5);
 const expectedMaps=[
 "u (i+8)+10*carry d (i+9)=2*d (i+8)+1+backCarry d (L+3) (i+9)",
 "r (i+8)+10*carry u (i+9)=2*u (i+8)+1+backCarry u (L+3) (i+9)",
 "q (i+8)+10*(carry r (i+9)+1)=2*r (i+8)+backCarry r (L+3) (i+9)",
 "s (i+8)+10*(carry q (i+9)+1)=q (i+8)+18+1+backCarry q (L+3) (i+8)",
 "v (i+8)+10*(carry s (i+9)+1)=2*s (i+8)+backCarry s (L+4) (i+9)"
 ];
 expectedMaps.forEach((v,n)=>C("inherited-map-"+n,eq(map5[n],v)));
 const proofAnchors=I.proof_anchors;
 for(const [name,needle]of Object.entries(proofAnchors))C("proof-port-"+name,d.proof.includes(needle));
 C("manual-topics16",I.manual_topics.length===16&&I.manual_topics.every(x=>x.topic&&x.assessment));
 const auditPieces=aud.body.split(/^example\b/m);
 C("five-complete-audits",auditPieces.length===6);
 const qname=A.module+"."+A.endpoint,conditionArgs=["hDT","hRT","hGuardT","hQX"];
 const auditSummary=[];
 for(let n=0;n<5;n++){
  const t="theorem audit"+n+auditPieces[n+1],at=t.indexOf(":=");
  const ad=D(t.slice(0,at)+":= by\n  exact "+t.slice(at+2),"audit"+n);
  const header=d.header+conditions.slice(0,n).map((x,j)=>" ("+conditionArgs[j]+" : "+x+")").join("");
  const result=n===0?d.result:arrows.slice(n).join(" → ");
  const call=qname+" "+d.args.join(" ");
  const proof=n===0?"exact "+call:"exact ("+call+").2 "+conditionArgs.slice(0,n).join(" ");
  C("audit-arity-"+(63+n),ad.args.length===63+n);
  C("audit-header-"+(63+n),eq(ad.header,header));
  C("audit-result-"+(63+n),eq(ad.result,result));
  C("audit-call-"+(63+n),eq(ad.proof,proof));
  auditSummary.push({arity:ad.args.length,condition_arguments:ad.args.slice(63)});
 }
 C("audit-selected-import",aud.body.startsWith("import "+A.module+"\n")&&(aud.body.match(/^import /gm)||[]).length===1);
 C("one-full-axiom-query",(aud.body.match(/^#print axioms /gm)||[]).length===1&&aud.body.includes("#print axioms "+qname));
 C("source-query-unrun",!/^#print\b/m.test(src.body)&&A.observed_axioms===null&&ar.observed_axioms===null);
 for(const [sha,w]of Object.entries(inv.pool)){const r=checkBody("inverse-body-"+sha,w);C("inverse-key-"+sha,!!r&&r.computed_git_blob===sha);}
 let stages=0,positions=0;
 const forward=(body,pos,key,remove,insert)=>{
  let out="",at=0,valid=true;
  for(const q of [...pos].sort((a,b)=>a[key]-b[key])){
   if(!Number.isSafeInteger(q[key])||q[key]<at||body.slice(q[key],q[key]+q[remove].length)!==q[remove])valid=false;
   out+=body.slice(at,q[key])+q[insert];at=q[key]+q[remove].length;
  }
  return{body:out+body.slice(at),valid};
 };
 for(const pair of inv.pairs){
  C("inverse-pair-start-"+pair.role,sameRec(pair.before,pair.stages[0].before));
  C("inverse-pair-end-"+pair.role,sameRec(pair.after,pair.stages.at(-1).after));
  let last=pair.before;
  for(const st of pair.stages){
   stages++;positions+=st.positions.length;
   const before=inv.pool[st.before.computed_git_blob].body,after=inv.pool[st.after.computed_git_blob].body;
   C("inverse-continuity-"+st.name,sameRec(last,st.before));
   const f=forward(before,st.positions,"before_start","removed","inserted"),b=forward(after,st.positions,"after_start","inserted","removed");
   C("inverse-forward-"+st.name,f.valid&&f.body===after);
   C("inverse-reverse-"+st.name,b.valid&&b.body===before);
   last=st.after;
  }
 }
 C("inverse-census2-3-4-4",inv.pairs.length===2&&stages===3&&positions===4&&Object.keys(inv.pool).length===4);
 const before=get("source_before_private_binder_marking").body;
 C("only-two-private-underscore-edits",before.replace("(hc : c≤1) (hd : d≤1)","(_hc : c≤1) (_hd : d≤1)")===src.body);
 const old=D(before,A.endpoint);
 C("public-source-unchanged-through-private-edit",old.header===d.header&&old.result===d.result&&old.proof===d.proof);
 C("construction-history-preserved",hist.source_construction.first_source_preserved===true&&hist.pre_dispatch_history.every(x=>x.status.includes("ABORTED_BEFORE_DISPATCH"))&&hist.source_comparison_invocations===0);
 checkBody("checker-before-whole",ch.before);
 C("checker-preparation-not-actual-failure",ch.before_comparison_invocations===0&&ch.after_comparison_invocations===0&&ch.observed_failed_results.length===0&&sameRec(ch.after,get("checker").record));
 C("author237-read-not-replayed",ac.check_count===237&&ac.passed===237&&ac.failed===0&&ac.source_comparison_invocations===1&&ai.ordinal===1&&ai.previous_source_comparisons===0);
 C("author-intent-identities",sameRec(ai.checker,get("checker").record)&&sameRec(ai.complete_input,I.author_package.input.record));
 C("author-selected-identities",sameRec(idx.selected.source,src.record)&&sameRec(idx.selected.audit,aud.record)&&sameRec(ar.selected.source,src.record)&&sameRec(ar.selected.audit,aud.record));
 const pp=parse("parent_peer_review"),pi=parse("parent_peer_index");
 C("closed-parent198-reused",pp.status==="PASS_INDEPENDENT_SOURCE198_MANUAL14_NATIVE_PENDING"&&pi.status===pp.status&&sameRec(pp.selected.source,parent.record)&&sameRec(pp.selected.audit,get("parent_audit").record));
 C("parent-native-pending",pp.native_result===null&&pp.object===null&&pp.observed_axioms===null);
 const all=new Map(Object.entries(A.pool));for(const w of Object.values(I.author_package))all.set(w.record.computed_git_blob,w);
 C("fourteen-author-paths",idx.publication_files.length===13&&idx.publication_file_count_including_index===14);
 for(const row of idx.publication_files){const w=all.get(row.record.computed_git_blob);C("publication-"+row.path.split("/").at(-1),!!w&&sameRec(w.record,row.record));}
 C("review-operations-source-only",I.operations.native===0&&I.operations.author_gate_replay===0&&I.operations.old_gate_replay===0&&I.operations.finite_search===0&&I.operations.original_requests===0&&I.operations.actual_decoder===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-zero-gap437-qx16-independent-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON_PRESERVE_COMPLETE":"PASS_INDEPENDENT_SOURCE_NATIVE_PENDING",reviewer:437,selected:{source:src.record,audit:aud.record},check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,audits:auditSummary,manual_helper_count:I.helper_assessments.length,manual_topic_count:I.manual_topics.length,inverse:{pairs:inv.pairs.length,stages,positions,whole_bodies:Object.keys(inv.pool).length},source_comparison_invocations:1,selected_source_correction:false,native_result:null,object:null,observed_axioms:null,operations:I.operations};
}