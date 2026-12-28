function observeTenGComposition(I,U){
 const obs=[],get=k=>I.pool[I.roles[k]].body,norm=x=>x.replace(/\s+/g,"");
 const req=(v,m)=>{if(!v)throw Error(m);};
 const group=(id,topic,fn)=>{try{fn();obs.push({id,topic,pass:true});}catch(e){obs.push({id,topic,pass:false,error:String(e.message||e)});}};
 function dec(s,m){const p=s.indexOf(m);req(p>=0,"missing "+m);const b=s.indexOf(":=",p);req(b>=0,"proof delimiter");const x=s.slice(p+m.length,b).trim();let d=0,j=-1;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]===":"&&d===0){j=i;break;}}req(j>=0,"header delimiter");return{header:x.slice(0,j).trim(),result:x.slice(j+1).trim(),proof:s.slice(b)};}
 const s=get("source"),a=get("audit"),p=dec(s,"theorem "+I.expected.endpoint),d=dec(get("core_source"),"theorem f_prefix_forces_nongrowing_predecessor"),au=dec(a,"example");
 group("01","Selected and complete direct-body custody",()=>{for(const[sha,v]of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(r,v.record,sha);req(r.computed_git_blob===sha,"pool key");}req(I.whole_body_count===Object.keys(I.pool).length,"body count");const F=JSON.parse(get("first"));req(F.selected.source.computed_git_blob===I.roles.source&&F.selected.audit.computed_git_blob===I.roles.audit,"first pair changed");});
 group("02","Same full12 caller, whole eleven-case first conjunct and full audit",()=>{
   req(norm(p.header)===norm(d.header.replace("(ht : 1 ≤ t)","(ht : 10 ≤ t)")),"caller changed beyond age");
   req(norm(p.header)===norm(I.expected.header)&&norm(p.result)===norm(I.expected.result),"selected full contract");
   let depth=0,end=-1;req(p.result[0]==="(","first conjunct outer");for(let i=0;i<p.result.length;i++){if(p.result[i]==="(")depth++;if(p.result[i]===")"){depth--;if(depth===0){end=i;break;}}}req(end>=0&&norm(p.result.slice(1,end))===norm(d.result),"whole parent missing");
   req(norm(au.header)===norm(p.header)&&norm(au.result)===norm(p.result),"audit type");
   for(const x of[s,a])req(x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&x.includes("open SevenColumnProjection"),"namespace provider");
 });
 group("03","Exact one-Nat age and SAME full12/full8 operands",()=>{
   const z=norm(s);for(const x of[
    "private theorem preceding_age (t : Nat) (ht : 10 ≤ t) : 1 ≤ t ∧ 9 ≤ t - 1 := by omega",
    "FPrefixForcedNongrowing.f_prefix_forces_nongrowing_predecessor n t hn hTime.1 g f K M hg hf hM hWord",
    "have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 8) hWhole.1",
    "GFourteenRankEightCertificate.numeric_after_nine_no_g_fourteen n (t - 1) hn hTime.2 g K hg hK5"
   ])req(z.includes(norm(x)),"missing ordered inlet "+x);
   req((s.match(/FPrefixForcedNongrowing\.f_prefix_forces_nongrowing_predecessor/g)||[]).length===1,"core call count");
   req((s.match(/GFourteenRankEightCertificate\.numeric_after_nine_no_g_fourteen/g)||[]).length===1,"certificate call count");
   req(norm(get("certificate_source")).includes(norm("theorem numeric_after_nine_no_g_fourteen (n t : Nat) (hn : 0 < n) (ht : 9 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : wordPrefix (columnSum d L) 5 ≠ [6,8,2,4,14]")),"certificate full8 API");
 });
 group("04","Correct branch projections, exact forbidden word and sixteen surviving ports",()=>{
   const z=norm(s);
   for(const x of[
    "refine ⟨hWhole,hNo,?_⟩",
    "⟨_,_,_,_,hG0,hLowOne,hLowTwo,hBackOne,hBackThree,hCases⟩",
    "⟨_,hF4,hG1,hG2,hG3,hLowThree,hLowFour,hBackTwo,hBackFour,hFifth⟩",
    "(hSeven.1.symm.trans hF16)",
    "⟨hF4,hG0,hG1,hG2,hG3,hG4,hLowOne,hLowTwo,hLowThree,hLowFour,hLowFive,hBackOne,hBackTwo,hBackThree,hBackFour,hBackFive⟩",
    "change [columnSum g K 0,columnSum g K 1,columnSum g K 2,columnSum g K 3,columnSum g K 4] = [6,8,2,4,14]",
    "rw [hG0,hG1,hG2,hG3,hG4]"
   ])req(z.includes(norm(x)),"branch or prefix mismatch "+x);
   req(norm(p.result).includes(norm("wordPrefix (columnSum g K) 5 ≠ [6,8,2,4,14]")),"missing exclusion");
   req(norm(p.result).includes(norm("(columnSum f M 1 = 16 → "+I.expected.sharp+")")),"returned conditional changed");
   req(norm(get("prefix_provider")).includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")),"wordPrefix API");
 });
 group("05","Exact text creation inverse and preserved parent histories",()=>{
   const V=JSON.parse(get("inverse"));req(V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.whole_bodies===3,"inverse counts");
   const apply=(x,sp)=>{let z=x;for(const e of sp){req(z.slice(e.position,e.position+e.delete_text.length)===e.delete_text,"delete mismatch");z=z.slice(0,e.position)+e.insert_text+z.slice(e.position+e.delete_text.length);}return z;};
   for(const pair of V.pairs){let cur=V.pool[pair.initial].body;for(const st of pair.stages){const next=apply(cur,st.forward);req(next===V.pool[st.after].body,"forward");req(apply(next,st.reverse)===cur,"reverse");cur=next;}req(cur===V.pool[pair.final].body,"final");}
   const H=JSON.parse(get("history"));req(H.selected_changes_after_first.length===0&&H.first_source_comparison_invocations===0,"first history");
   req(get("core_peer_review").includes(I.roles.core_source)&&get("certificate_peer_review").includes(I.roles.certificate_source),"exact closed dependency join");
 });
 group("06","Solver-free public composition and complete audit application",()=>{
   req(!/\bomega\b/.test(p.proof),"public omega");
   const c=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");req(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(c),"forbidden proof operation");req(!/^\s*(?:axiom|constant)\b/m.test(c),"new axiom");
   req((c.match(/^private theorem /gm)||[]).length===1,"one new helper");
   req(norm(a).includes(norm(":= "+I.expected.endpoint+" n t hn ht g f K M hg hf hM hWord")),"audit operands");
   req(a.includes("#print axioms "+I.expected.module+"."+I.expected.endpoint),"axiom audit");
   req(I.operations_before_intent.source_comparison===0&&I.operations_before_intent.native===0&&I.operations_before_intent.rank===0,"scope counters");
 });
 return{schema:"p196.ten-g-author-observations.v1",status:obs.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURES",observations:obs,summary:{total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass).length},operations:{new_static_source_comparison:1,author_replay:0,ancestor_replay:0,lean:0,native:0,inverse:0,rank:0,finite_search:0},qualification:"One new static composition and text-custody comparison; no old proof or certificate is executed."};
}
