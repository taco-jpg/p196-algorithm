function compareZeroTenFourthTail437(I,U,P,X){
 const checks=[],add=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence}),norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ident=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256;};
 const A=JSON.parse(I.author_input.body),E=I.expected;
 const s=A.pool[A.roles.source].body,a=A.pool[A.roles.audit].body,p=A.pool[A.roles.parent_source].body;
 const d=P(s,E.public_name),parent=P(p,E.parent_name),profile=E.profile.join(" ∧ ");
 for(const name of E.copies){const donor=name==="scalar_carry_one_lower"?A.roles.canonical_donor:A.roles.parent_source;add("literal-copy:"+name,P(s,name).declaration===P(A.pool[donor].body,name).declaration,{donor,name});}
 for(const h of I.manual.helpers)add("manual-declaration:"+h.name,P(s,h.name).declaration===h.whole_declaration,{nat_parameters:h.nat_parameters,kind:h.kind});
 add("manual-coverage",I.manual.helpers.length===13&&I.manual.topics.length===13,{helpers:13,topics:13,manual_is_not_native:true});
 const incoming=P(A.pool[A.roles.incoming_source].body,E.incoming_name);
 add("incoming-full7-API",eq(incoming.args,["a","N","ha","hN","h0","h1","h2"])&&norm(incoming.header).includes(norm("(hN : 4≤N)"))&&norm(incoming.result)===norm("nextColumns a N 3≤14"),{header:incoming.header,result:incoming.result});
 const operands=X.call(d.proof,E.incoming_name,"\n  rw [hActualMap 3");
 add("incoming-seven-operands",eq(operands.map(norm),E.incoming_operands.map(norm)),operands);
 const anchors=[
 ["history-width","have hWL : W=L := hWidth.symm.trans hWidthZero"],
 ["finite-Q-map","have hQMap : ∀ i, i<L → Q u L i=columnSum g W i"],
 ["same-incoming-clock","DecimalWidthGrowth.numeric196_width_bounds (t-7)"],
 ["original-clock-bound","have ht : 110≤t := hCommon.1"],
 ["incoming-width-derived","have hN4 : 4≤N := fourth_incoming_width t N ht hLower"],
 ["step-clock","change Canonical (orbit 196 (t-7+1)) p L rw [fourth_predecessor_clock t ht] exact hp"],
 ["canonical-next-representation","representation_next (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)"],
 ["canonical-width-agreement","DecimalPrefixObstruction.canonical_columns_agree (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep"],
 ["actual-map-orientation","exact (hRep i hiNext).symm.trans (hSame i hiNext)"],
 ["bound-at-fourth","rw [hActualMap 3 hI3] at hUpper"],
 ["all-window-orientations","hUpper hUBound hTBound hRBound hUWindow.symm hTWindow.symm hRWindow.symm hUEmit hTEmit hREmit"],
 ["original-G3","have hG3 : columnSum g W 3=9 := (hQMap 3 hI3).symm.trans hQ3"]
 ];
 for(const [name,anchor] of anchors)add("proof-anchor:"+name,norm(d.proof).includes(norm(anchor)),anchor);
 for(const row of ["u","(T u L)","(R u L)"]){const symmetry=row==="u"?"hu":row==="(T u L)"?"hT":"hR";const term=`folded_carry_transition ${row} L 3 hI3 ${symmetry}.2.2.2.1`;add("reflected-window:"+row,norm(d.proof).includes(norm(term)),term);}
 const assembly=P(s,"fourth_following_profile");
 add("R-lower-before-middle",assembly.proof.indexOf("scalar_carry_one_lower")>=0&&assembly.proof.indexOf("scalar_carry_one_lower")<assembly.proof.indexOf("fourth_middle_nine")&&assembly.proof.includes("hVLower"),{required_inlet:"(v+j)/10=1 with j≤1"});
 const exactTuple="exact ⟨"+E.result_terms.join(",")+"⟩";add("all-twenty-result-projections",norm(d.proof).includes(norm(exactTuple)),E.result_terms);
 add("public-no-solver-or-hole",!/\b(?:omega|sorry|admit|native_decide)\b/.test(d.proof),{ordinary_definitional_rfl_preserved:true});
 const noComments=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("source-no-axiom-or-hole",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\b/m.test(noComments),{documentation_excluded_from_scan:true});
 const f=A.pool[A.roles.foundation].body,c=A.pool[A.roles.canonical_columns].body;
 const api=[
 ["numeric196_width_bounds",f,["K"],"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"],
 ["canonical_columns_agree",c,["n","d","e","L","W","hd","he"],"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"],
 ["folded_carry_transition",f,["q","L","i","hi","hs"],"carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
 ["folded_emission_no_overflow",f,["q","L","i","hi","hs","hc"],"nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"]
 ];
 for(const [name,body,args,result] of api){const v=P(body,name);add("direct-API:"+name,eq(v.args,args)&&norm(v.result)===norm(result),{args:v.args,result:v.result});}
 const V=JSON.parse(A.pool[A.roles.inverse].body);add("inverse-schema",eq(V.counts,{pairs:2,stages:4,positions:8,pooled_bodies:5})&&Object.keys(V.pool).length===5,V.counts);
 for(const [git,w] of Object.entries(V.pool))add("inverse-whole-body:"+git,ident(w)&&w.record.computed_git_blob===git,w.record);
 const apply=(body,spans)=>{for(const z of spans){if(!Number.isSafeInteger(z.offset)||z.offset<0||typeof z.remove!=="string"||typeof z.insert!=="string")return null;if(body.slice(z.offset,z.offset+z.remove.length)!==z.remove)return null;body=body.slice(0,z.offset)+z.insert+body.slice(z.offset+z.remove.length);}return body;};
 let stages=0,positions=0;
 for(const pair of V.pairs){
  let current=pair.original,chain=true;
  for(const st of pair.stages){chain=chain&&st.before===current;stages++;positions+=st.forward.length;const before=V.pool[st.before].body,after=V.pool[st.after].body;add("inverse-forward:"+pair.id+":"+st.id,apply(before,st.forward)===after,{before:st.before,after:st.after,spans:st.forward.length});add("inverse-reverse:"+pair.id+":"+st.id,apply(after,st.reverse)===before,{spans:st.reverse.length});current=st.after;}
  add("inverse-chain:"+pair.id,chain&&current===pair.selected&&pair.selected===A.roles[pair.id],{original:pair.original,selected:pair.selected});
 }
 add("inverse-counts-derived",stages===4&&positions===8,{stages,positions});
 for(const [role,pin] of [["parent_peer_review",A.roles.parent_source],["incoming_peer_review",A.roles.incoming_source]]){const R=JSON.parse(A.pool[A.roles[role]].body);add("closed-dependency:"+role,R.status.startsWith("PASS")&&R.selected.source.computed_git_blob===pin,{status:R.status,selected:R.selected.source});}
 const AR=JSON.parse(I.author_records.review.body),AC=JSON.parse(I.author_records.checks.body);
 add("author-first98-reused",AC.count===98&&AC.passed===98&&AC.failed.length===0&&AR.source_comparison.invocations===1,{count:AC.count,invocations:AR.source_comparison.invocations,replayed:false});
 add("author-unknown-central-order-retained",AR.history.central_relay_order==="UNKNOWN",{central_order:AR.history.central_relay_order,frozen_fence:AR.history.frozen_source_scope.fence,current_fence:AR.history.current_external_relay.fence});
 add("peer-scope-and-zero-execution",I.scope.agent===437&&I.scope.event===14088&&I.execution_before.new_source_comparison===0&&I.execution_before.native===0,{scope:I.scope,execution_before:I.execution_before});
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-zero-g2ten-fourth-independent437-tail-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON",checks,count:checks.length,passed:checks.length-failed.length,failed,qualification:"Static byte/interface/inverse observations with separately recorded manual mathematics; not Lean validation.",native:0,author_or_ancestor_replay:0};
}
