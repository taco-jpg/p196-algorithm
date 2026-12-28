function reviewQX15Source437(I,U){
 const checks=[],C=(name,ok,evidence)=>checks.push({name,pass:!!ok,...evidence===undefined?{}:{evidence}});
 const identity=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const[k,w]of Object.entries(I.whole))C("whole-"+k,same(identity(w),w.record));
 C("complete-author-input",same(identity(I.author_input),I.author_input.record)&&I.author_input.record.computed_git_blob==="7ae24495d504846f9f7fc5124bc0fb92d32422a2");
 const A=JSON.parse(I.author_input.body),get=k=>A.pool[A.roles[k]],json=k=>JSON.parse(get(k).body);
 for(const[sha,w]of Object.entries(A.pool))C("pool-"+sha,same(identity(w),w.record)&&w.record.computed_git_blob===sha);
 C("99-whole-bodies",Object.keys(A.pool).length===99&&A.whole_body_count===99);
 for(const[k,sha]of Object.entries(A.roles))C("role-"+k,!!A.pool[sha]&&A.pool[sha].record.computed_git_blob===sha);
 for(const[k,w]of Object.entries(I.tools))C("tool-"+k,same(identity(w),w.record));
 const P=Function(I.tools.parser.body+";return parseDH16Declaration;")(),X=Function("return ("+I.tools.lexical.body+")")()();
 const norm=s=>X.strip(s).replace(/\s+/g,""),eq=(a,b)=>norm(a)===norm(b);
 const proj=(s,path)=>{for(const b of path.split(".").filter(Boolean)){const a=X.split(X.strip(s),"∧");if(a.length<2)throw Error("bad projection "+path);s=b==="1"?a[0]:a.slice(1).join(" ∧ ");}return s;};
 const app=s=>X.split(X.strip(s),"→").slice(1).join(" → ");
 const src=get("source"),aud=get("audit"),parent=get("parent_source"),d=P(src.body,A.endpoint),p=P(parent.body,A.parent_endpoint),m=json("map"),inv=json("inverse");
 const parts=X.split(X.strip(d.result),"∧"),cond=X.split(X.strip(parts[1]),"→"),profile=X.split(X.strip(cond.at(-1)),"∧");
 C("selected-source",src.record.computed_git_blob==="49fa4d71d1cd79b90e83fe72649baa1b861953b2");
 C("selected-audit",aud.record.computed_git_blob==="550e9732c580640a7b7e53cb0da79550fe6e1c86");
 C("literal-original63-header",d.header===p.header&&d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(I.expected.original_args));
 C("whole-parent-result",parts.length===2&&eq(parts[0],p.result));
 C("single-parent-import",JSON.stringify([...src.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([A.parent_module]));
 const parentfq=A.parent_module+"."+A.parent_endpoint,ops=X.call(d.proof,parentfq,"refine");
 C("one-parent-call63",d.proof.split(parentfq).length===2&&ops.length===63);
 I.expected.original_args.forEach((x,i)=>C("parent-operand-"+(i+1),ops[i]===x));
 C("parent-first-conjunct",d.proof.includes("refine ⟨hWhole, ?_⟩"));
 C("four-returned-conditions",cond.length===5);
 I.expected.conditions.forEach((x,i)=>C("returned-condition-"+(i+1),eq(cond[i],x)));
 C("thirteen-profile-groups",profile.length===13);
 I.expected.profiles.forEach((x,i)=>C("complete-profile-"+(i+1),eq(profile[i],x)));
 const rowParts=X.split(X.strip(profile[3]),"∨");
 C("seven-correlated-rows",rowParts.length===7);
 I.expected.rows.forEach((r,i)=>C("literal-correlated-row-"+(i+1),eq(rowParts[i],["d","u","r","q","s"].map((x,j)=>x+" (i+9)="+[r.D,r.U,r.R,r.Q,r.S][j]).join(" ∧ "))));
 C("S7-S8-retained",I.expected.rows.some(r=>r.S===7)&&I.expected.rows.some(r=>r.S===8)&&profile[3].includes("s (i+9)=7")&&profile[3].includes("s (i+9)=8"));
 const base=proj(p.result,"1"),dt=app(proj(base,"1.1.2")),rt=app(proj(dt,"2")),common=app(proj(rt,"2")),cp=X.split(X.strip(common),"∧");
 C("fourteen-inherited-common-groups",cp.length===14);
 C("inherited-X-room",eq(cp[0],"i+8<L"));
 C("inherited-seven-X-bits",eq(cp[5],I.expected.X_bits));
 C("inherited-five-X-maps",eq(cp[11],I.expected.X_maps));
 const upstream=app(proj(base,"1.1.1.2"));
 C("upstream-reflected-E-X",eq(proj(upstream,"2.2.2.1.2.2.2"),"backCarry e (L+2) (i+8)=1"));
 C("closed-DX9-exclusion",eq(proj(app(app(app(proj(base,"1.2")))),"1"),"d (i+8)≠9"));
 C("common-exact-projection",d.proof.includes("(((hBase.1.1.2 hDT).2 hRT).2 hGuardT)"));
 C("upstream-exact-projection",d.proof.includes("hBase.1.1.1.2 hDT")&&d.proof.includes("hUpstream.2.2.2.1.2.2.2"));
 C("E-X-phase-selected",d.proof.includes("have hECase : e (i+8)=13 ∧ carry e (i+9)=1")&&d.proof.includes("(hBase.1.2 hDT hRT hGuardT).1 hNine.1"));
 const maps=X.split(X.strip(profile[11]),"∧");
 C("seven-returned-balances",maps.length===7);
 I.expected.balances.forEach((s,i)=>C("balance-"+(i+1),eq(maps[i],s)));
 const proofAnchors=[
 ["U-next-reflected-zero","q15_u_x_ports (carry u (i+9)) (backCarry u (L+3) (i+9)) hUX"],
 ["A-both-phases","rcases hAPhase with hLow | hHigh"],
 ["A-normalized-high-phase","exact q15_a_high_normalize"],
 ["A-upper-window","hAc.2.2.2.2.2.2.1"],
 ["E-upper-bound","have hECap : e (i+9)≤15"],
 ["D-pre-inlets","hDCap hULower hDMap"],
 ["E-profile-inlets","hDUPre.1 hECap"],
 ["E-full-column","[ScalarColumn,hECase.2,Nat.add_assoc] using hEc"],
 ["DU-filter-after-E","hDE.1 hDUPre.2"],
 ["UR-current-zero-bits","[ScalarColumn,hUPorts.1,hUPorts.2,hUYPorts.1,Nat.add_assoc] using hUc"],
 ["Q-growing-predecessor","[hYPred,hQX,hQPorts.1,hQPorts.2,Nat.add_assoc] using h"],
 ["Q-current-column","[ScalarColumn,hQPorts.1,Nat.add_assoc] using hQc"],
 ["S15-parent-profile","exact hFifteenRow.2"],
 ["S-current-low","[ScalarColumn,hSVInput.2.1,Nat.add_assoc] using hSc"],
 ["V-current-low","[ScalarColumn,hSVInput.2.2,Nat.add_assoc] using hVc"],
 ["guard-current-lows","simpa only [hSVInput.2.1,hSVInput.2.2] using"],
 ["guard-next-bits","q15_guard_iff (s (i+9)) (backCarry s (L+4) (i+10))"],
 ["return-all-profiles","hRowsY.1,⟨hECase.2,hDE.2⟩,hDU.2,hQS.2,hSVInput.1,hSVY.2,hVY"],
 ["return-all-balances","⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hVMap⟩,hGuard"]
 ];
 for(const[name,s]of proofAnchors)C("proof-"+name,d.proof.includes(s));
 const copied=m.copied_declarations;
 C("eleven-copies",copied.length===11);
 for(const c of copied){
  const ds=P(src.body,c.name).declaration,donor=P(parent.body,c.name).declaration;
  C("copy-parent-"+c.name,ds===donor);
  C("copy-map-"+c.name,ds===c.declaration.trim());
 }
 const hNames=I.helper_assessments.map(x=>x.name);
 C("twenty-four-new-helpers",hNames.length===24&&new Set(hNames).size===24&&m.new_helpers.length===24);
 let maxNat=0;
 for(const h of I.helper_assessments){
  const a=P(src.body,h.name),row=m.new_helpers.find(x=>x.name===h.name);
  const nat=[...a.header.matchAll(/\(([\w\s]+)\s*:\s*Nat\)/g)].flatMap(x=>x[1].trim().split(/\s+/));
  maxNat=Math.max(maxNat,nat.length);
  C("helper-whole-"+h.name,a.declaration===h.declaration);
  C("helper-header-"+h.name,a.header===row.header);
  C("helper-conclusion-"+h.name,a.result===row.result);
  C("helper-proof-"+h.name,a.proof===row.proof);
  C("helper-Nat-bound-"+h.name,nat.length<=5&&JSON.stringify(nat)===JSON.stringify(row.nat_parameters));
  C("helper-manual-assessed-"+h.name,typeof h.assessment==="string"&&h.assessment.length>0);
 }
 C("max-five-Nat",maxNat===5);
 const guard=P(get("guard_source").body,"DoubleLowGuard");
 C("literal-guard-definition",eq(guard.proof,I.expected.guard_definition));
 C("guard-not-added-to-header",!d.header.includes("i+9"));
 C("guard-returned-iff",profile[12].includes("↔")&&eq(profile[12],I.expected.profiles[12]));
 C("only-Y-le-L",eq(profile[0],"i+9≤L")&&!cond.at(-1).includes("i+9<L"));
 C("no-source-sorry",!/\b(sorry|admit|unsafe)\b/.test(src.body)&&!/^axiom /m.test(src.body));
 C("public-solver-zero",!/\b(omega|native_decide|aesop|simp_all)\b/.test(d.proof));
 C("map-exact-header",m.original_header===d.header);
 C("map-whole-parent",eq(m.whole_parent_result,p.result));
 C("map-exact-result",eq(m.selected_public_result,d.result));
 C("map-exact-proof",m.exact_public_proof===d.proof);
 C("map-exact-new-conditional",eq(m.exact_new_conditional,parts[1]));
 C("map-seven-rows",JSON.stringify(m.correlated_rows)===JSON.stringify(I.expected.rows));
 C("map-no-new-room-or-guard",m.guardY_is_not_a_premise===true&&m.strict_Y_room_not_assumed_or_claimed===true);
 const auditChunks=aud.body.split(/^example\b/m),fq=A.module+"."+A.endpoint,extra=["hDT","hRT","hGuardT","hQX"],audits=[];
 C("five-audit-examples",auditChunks.length===6);
 for(let i=0;i<5;i++){
  const ad=P("theorem audit"+i+auditChunks[i+1],"audit"+i),args=I.expected.original_args.concat(extra.slice(0,i));
  C("audit-arity-"+(i+1),ad.args.length===63+i&&JSON.stringify(ad.args)===JSON.stringify(args));
  C("audit-original-header-"+(i+1),ad.header.startsWith(d.header));
  C("audit-complete-type-"+(i+1),eq(ad.result,i===0?d.result:cond.slice(i).join(" → ")));
  const call=fq+" "+I.expected.original_args.join(" ");
  C("audit-exact-call-"+(i+1),eq(ad.proof,i===0?call:"("+call+").2 "+extra.slice(0,i).join(" ")));
  C("audit-one-selected-use-"+(i+1),ad.proof.split(fq).length===2);
  audits.push({arity:ad.args.length,complete_type:true,extra:extra.slice(0,i)});
 }
 C("full-axiom-query",(aud.body.match(/^#print axioms /gm)||[]).length===1&&aud.body.includes("#print axioms "+fq));
 let stages=0,positions=0;
 for(const[sha,w]of Object.entries(inv.pool))C("inverse-body-"+sha,same(identity(w),w.record)&&w.record.computed_git_blob===sha);
 for(const pair of inv.pairs){
  let last=pair.before;
  for(const stage of pair.stages){
   stages++;
   const b=inv.pool[stage.before.computed_git_blob].body,a=inv.pool[stage.after.computed_git_blob].body;
   C("inverse-continuity-"+pair.role,same(last,stage.before));
   let forward=b,reverse=a;
   for(const s of stage.spans.slice().sort((x,y)=>y.before_start-x.before_start)){
    positions++;C("inverse-removed-"+pair.role,forward.slice(s.before_start,s.before_start+s.removed.length)===s.removed);
    forward=forward.slice(0,s.before_start)+s.inserted+forward.slice(s.before_start+s.removed.length);
   }
   for(const s of stage.spans.slice().sort((x,y)=>y.after_start-x.after_start)){
    C("inverse-inserted-"+pair.role,reverse.slice(s.after_start,s.after_start+s.inserted.length)===s.inserted);
    reverse=reverse.slice(0,s.after_start)+s.removed+reverse.slice(s.after_start+s.inserted.length);
   }
   C("inverse-forward-"+pair.role,forward===a);C("inverse-reverse-"+pair.role,reverse===b);last=stage.after;
  }C("inverse-pair-end-"+pair.role,same(last,pair.after));
 }
 C("inverse-2-2-2-3",inv.pairs.length===2&&stages===2&&positions===2&&Object.keys(inv.pool).length===3);
 const fc=json("first_complete"),ar=JSON.parse(I.whole.author_review.body),idx=JSON.parse(I.whole.author_index.body),first=JSON.parse(I.whole.author_first_result.body),focus=JSON.parse(I.whole.author_focus_result.body),corr=JSON.parse(I.whole.author_correction.body);
 C("first-selected-source-literal",fc.selected.source.body===src.body&&same(fc.selected.source.record,src.record));
 C("first-selected-audit-literal",fc.selected.audit.body===aud.body&&same(fc.selected.audit.record,aud.record));
 C("author-current-selected",same(idx.selected.source,src.record)&&same(idx.selected.audit,aud.record)&&same(ar.selected.source,src.record));
 C("author-first257-1",first.check_count===258&&first.passed===257&&first.failed===1);
 C("author-focused9",focus.check_count===9&&focus.failed===0&&focus.effective_resolved_original_observations===258);
 C("author-no-whole-replay",idx.comparison_history.full_replay===0&&corr.counts.full_comparison_replays===0&&focus.full_gate_replayed===false);
 C("author-no-source-edit",idx.comparison_history.selected_edits===0&&focus.selected_edits===0);
 const pi=json("parent_peer_index"),pr=json("parent_peer_review");
 C("closed-parent-source",JSON.stringify(pi).includes(parent.record.computed_git_blob)&&JSON.stringify(pr).includes(get("parent_audit").record.computed_git_blob));
 C("closed-parent-status",pi.status.startsWith("PASS")&&pr.status.startsWith("PASS"));
 C("manual18",I.manual_topics.length===18);
 C("source-only",A.native_result===null&&A.object===null&&A.observed_axioms===null&&I.operations.native===0&&I.operations.author_replay===0&&I.operations.ancestor_replay===0&&I.operations.finite_search===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-zero-gap437-qx15-independent-checks-v1",status:failed.length?"FAIL_PRESERVE_COMPLETE":"PASS_SOURCE_ONLY_NATIVE_PENDING",reviewer:437,author:436,selected:{source:src.record,audit:aud.record},check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,manual_topics:18,helper_assessments:24,max_new_Nat_values:maxNat,correlated_rows:I.expected.rows,audits,inverse:{pairs:2,stages,positions,complete_bodies:Object.keys(inv.pool).length},source_comparison_invocations:1,operations:I.operations,native_result:null,object:null,observed_axioms:null};
}
