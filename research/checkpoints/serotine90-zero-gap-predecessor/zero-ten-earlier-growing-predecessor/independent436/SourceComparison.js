function reviewActualEarlierGrowing436(P,U) {
 const I=JSON.parse(P.author_complete_input.body), B=r=>I.pool[I.roles[r]].body;
 const C=JSON.parse(B("construction")), S=B("source"), A=B("audit"), F=B("foundation");
 const observations=[], check=(name,ok,detail)=>observations.push({name,pass:ok===true,detail});
 const norm=x=>x.replace(/\s+/g," ").trim();
 function declaration(s,marker,start=0) {
   const at=s.indexOf(marker,start), rs=s.indexOf(":\n",at), pe=s.indexOf(" := by\n",rs);
   if(at<0||rs<at||pe<rs)throw Error("declaration boundary "+marker);
   return {at,head:s.slice(at+marker.length,rs),result:s.slice(rs+2,pe).trim(),proof:s.slice(pe+7),proofAt:pe};
 }
 const ep="global_not_nine_three_nongrowing_zero_ten_earlier_growing_predecessor";
 const parentEp="global_not_nine_three_nongrowing_zero_ten_earlier_two_words";
 const ns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierGrowingPredecessor";
 const d=declaration(S,"theorem "+ep),p=declaration(B("parent_source"),"theorem "+parentEp);
 const ex=[...A.matchAll(/^example\b/gm)].map(m=>declaration(A,"example",m.index));
 const core=declaration(B("core_source"),"theorem two_earlier_prefixes_forced_growing");
 const bad=[];
 const identity=(w,label)=>{const g=U.rawIdentity(U.utf8Encode(w.body,33554432));if(g.computed_git_blob!==w.record.computed_git_blob||g.bytes!==w.record.bytes||g.sha256!==w.record.sha256)bad.push(label);};
 identity(P.author_complete_input,"author input");
 Object.entries(I.pool).forEach(([pin,w])=>{identity(w,pin);if(pin!==w.record.computed_git_blob)bad.push(pin+" key");});
 Object.entries(P.supplements).forEach(([k,w])=>identity(w,k));identity(P.manual,"manual");
 check("complete direct identities",bad.length===0,bad);
 check("selected whole construction and proof boundary",S===C.source_body&&A===C.audit_body&&(S.match(/^private theorem /gm)||[]).length===3&&!(/\b(sorry|admit|native_decide)\b/.test(S))&&!(/^axiom\s/m.test(S))&&!(/\bomega\b/.test(d.proof)),"Three private helpers; no public omega or proof holes.");
 const original="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)";
 check("literal original8 interface",norm(d.head)===norm(p.head)&&norm(d.head)===original&&JSON.stringify(C.original_arguments)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]),"No new caller premise.");
 check("whole parent first conjunct",C.parent_result===p.result&&d.result.startsWith("("+p.result+") ∧")&&d.proof.includes("refine ⟨hParent,?_⟩"),"Complete inherited result preserved.");
 check("whole selected parent before C extension",p.result.endsWith(C.selected_parent)&&C.selected_result===C.selected_parent+" ∧\n        "+C.new_predecessor&&d.result.endsWith(C.selected_result),"Same existential payload, followed by new C only.");
 const names=(txt,prefix,suffix)=>{const a=txt.indexOf(prefix);if(a<0)throw Error("name start "+prefix);const b=txt.indexOf(suffix,a+prefix.length);if(b<0)throw Error("name end");return txt.slice(a+prefix.length,b).split(",").map(x=>x.replace(/\s+/g,""));};
 const old=names(d.proof,"obtain ⟨","⟩ :=");
 const rebuilt=names(d.proof,"refine ⟨a,","⟩");rebuilt.unshift("a");
 check("SAME99 to107 ordered reconstruction",old.length===99&&JSON.stringify(old)===JSON.stringify(C.retained_names)&&rebuilt.length===107&&JSON.stringify(rebuilt.slice(0,99))===JSON.stringify(old)&&JSON.stringify(rebuilt.slice(99))===JSON.stringify(["c","M","hc","hM28","hC","hCLower","hCUpper","?_"]),"No a/N/j/b/K re-selection.");
 const g=P.supplements.global_interface.body;
 check("exact numeric clock and width API",g.includes("110 ≤ T ∧ Canonical (orbit 196 T) D ell")&&F.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&d.proof.includes("DecimalWidthGrowth.numeric196_width_bounds (t-9)")&&d.proof.includes("have hM28 : 28≤M := ninth_width t M hCommon.1 hCLower")&&d.proof.includes("Canonical (orbit 196 ((t-8)-1)) c M := by\n    rw [hClock.2]\n    exact hc"),"CommonFrame110 derives28, same canonical row at t-9.");
 const coreHead="(n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (c b : Nat → Nat) (M K : Nat) (hc : Canonical (orbit n (t - 1)) c M) (hb : Canonical (orbit n t) b K) (hM : 6 ≤ M) (hWord : wordPrefix (columnSum b K) 5 = [5,7,12,9,4] ∨ wordPrefix (columnSum b K) 5 = [5,7,12,9,9])";
 const call="196 (t-8) (by decide : 0<196) hClock.1 c b M K hcPrevious hb (Nat.le_trans (by decide : 6≤28) hM28) hWords";
 check("exact ordered full12 core call",norm(core.head)===coreHead&&norm(d.proof).includes(call),"All12 current operands match the exact core statement.");
 check("whole core result and retained conditional inlets",norm(core.result)===norm(C.core_result)&&C.new_profile.includes("("+C.core_result+")")&&C.new_profile.startsWith("(columnSum p L j=7 → L=2*j+3 →")&&d.proof.includes("have hKMiddle : K=2*j+2 := (hMidB hSeven hMinimal).2.1"),"Growth/prefix/correlated C4/seam all retained under the existing two conditions.");
 check("exact odd-center parity and reflections",d.proof.includes("odd_center_indices M K j hCore.2.1 hKMiddle")&&d.proof.includes("hC.2.2.2.2 j hjM hjFixed")&&d.proof.includes("change carry (columnSum c M) (M-j)=carry (columnSum c M) (j+1)")&&d.proof.includes("change carry (columnSum c M) (M-(j+1))=carry (columnSum c M) j")&&d.proof.includes("exact ⟨hCore,hMForm,hCenterEven,hBackCenter,hBackNext⟩"),"Same c/M/j throughout, no center re-classification.");
 check("full8 imported audit",ex.length===2&&norm(ex[0].head)===norm(d.head)&&ex[0].result===d.result&&A.includes("exact "+ns+"."+ep+" t ell W d e g hCommon hK3"),"Complete literal original conclusion.");
 const extra="(p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L) (hEleven : columnSum g W 0=11) (hcU : carry (columnSum p L) L=0) (hcT : carry (T (columnSum p L) L) L=0) (hcR : carry (R (columnSum p L) L) L=0) (hZero : columnSum g W 1=0) (hGTen : columnSum g W 2=10)";
 check("full17 imported audit",ex.length===2&&norm(ex[1].head)===original+" "+extra&&ex[1].result===C.selected_result&&norm(A).includes("exact ("+ns+"."+ep+" t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hZero hGTen"),"All nine returned operands and complete selected result.");
 const V=JSON.parse(B("inverse"));
 const directions=V.stages.map(t=>{const b=V.bodies[t.before].body,a=V.bodies[t.after].body,z=t.span;return z.start===0&&z.from===""&&b===""&&z.to===a&&a===(t.pair==="source"?S:A)&&b.slice(0,z.start)+z.to+b.slice(z.start+z.from.length)===a&&a.slice(0,z.start)+z.from+a.slice(z.start+z.to.length)===b;});
 check("whole creation inverse both directions",V.pairs===2&&V.positions===2&&V.stages.length===2&&Object.keys(V.bodies).length===3&&directions.every(Boolean)&&V.source_corrections===0,"2/2/2/3; data reconstruction only.");
 const cr=JSON.parse(P.supplements.core_peer_review.body),ar=JSON.parse(P.supplements.author_checks.body),pr=JSON.parse(B("parent_peer_review"));
 check("qualified history and late closed bindings",ar.total===7&&ar.passed===7&&ar.failed===0&&cr.selected.core_source.computed_git_blob===I.roles.core_source&&JSON.stringify(pr.selected).includes(I.roles.parent_source)&&I.dependency_status.core==="AUTHOR12_SOURCE_CLOSED_PEER437_ACTIVE_NATIVE_PENDING","Original pending-at-freeze label retained; exact later core peer joined externally, no replay.");
 return {status:observations.every(x=>x.pass)?"PASS_BOUNDED_INDEPENDENT_SOURCE_ONLY":"FAIL_BOUNDED_INDEPENDENT_SOURCE_ONLY",observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),selected:P.selected,first_invocation:true,native_calls:0,author_or_ancestor_replays:0,inverse_expansions:0,rank_computations:0};
}
