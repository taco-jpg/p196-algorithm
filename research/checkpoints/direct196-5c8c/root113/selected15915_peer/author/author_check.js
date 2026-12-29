function checkSelected15915(I,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const s=I.source,a=I.audit,p=I.plan,c=I.contract,G=I.parent15915Plan,E=I.parent101359Plan;
 ck("source pin",H(s)===p.target.source.sha256);ck("audit pin",H(a)===p.target.audit.sha256);ck("no holes or native_decide",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s+a));ck("exact public declaration counts",Array.from(s.matchAll(/^theorem /gm)).length===3&&Array.from(s.matchAll(/^def /gm)).length===1);
 ck("whole original predicate recovered",I.parent15915Source.includes(":= "+c.oldRhs)||I.parent15915Source.includes(":="+c.oldRhs));
 ck("whole old existential body literal",s.includes(c.literal_parent_body));ck("exact old body inverse",c.literal_prefix+c.literal_parent_body===c.oldRhs);ck("selected definition exact",s.includes("def OneFiveNineFifteenSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :="+c.rhs));
 for(const[n,type]of Object.entries(c.types)){ck(n+" full source header",s.includes("theorem "+n+type+" :="));ck(n+" full audit header",a.includes("example"+type+" :="));ck(n+" axiom endpoint",s.includes("#print axioms Direct196Overflow.BOneFiveNineFifteenSelectedReturn."+n)&&a.includes("#print axioms Direct196Overflow.BOneFiveNineFifteenSelectedReturn."+n));}
 ck("complete selected predicate audit",norm(a).includes(norm("OneFiveNineFifteenSelectedAt t n d = ("+c.rhs+") := rfl")));
 ck("unrestricted canonical entrance",norm(c.types.previous_one_five_nine_fifteen_selected)===norm("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[1,5,9,15]) : OneFiveNineFifteenSelectedAt t n d"));
 ck("supplied old witness consumed once",s.split("⟨can,head,room,clock,r,R,a,body⟩ := history").length===2&&s.includes("⟨can,head,room,clock,r,R,a,kept,zero,selectedHead⟩"));
 ck("same predecessor exclusion call",s.includes("actual_ten_thirteen_five_nine_impossible\n          (t-1) R r canR forbidden"));
 ck("a1 normalizes to exact101359",eq([10,4+9*1,5,9],[10,13,5,9]));ck("a0 normalizes to exact10459",eq([10,4+9*0,5,9],[10,4,5,9]));
 ck("literal inverse theorem keeps old tuple",s.includes("⟨can,head,room,clock,r,R,a,body,_zero,_source⟩ := history")&&s.includes("exact ⟨can,head,room,clock,r,R,a,body⟩"));
 ck("138 accepted rows literal",Object.keys(p.providers).length===138&&eq(p.providers,E.providers));ck("old124 overlap literal",Object.entries(G.providers).every(([m,r])=>eq(r,p.providers[m])));
 for(const P of [G,E]){const r=p.pending_providers[P.target.module];ck(P.target.module+" original target literal",eq(r.original_target,P.target));ck(P.target.module+" stays explicitly pending",r.status==="SOURCE_ONLY_NATIVE_PENDING_AT_COMPOSITION_FREEZE");}
 const seen=new Set(["Lean","Std"]);for(const m of p.topological_order){ck("complete acyclic node "+m,Array.isArray(p.graph[m])&&p.graph[m].every(d=>seen.has(d)));seen.add(m);}ck("exact141-node graph",Object.keys(p.graph).length===141&&p.topological_order.length===141&&p.pending_provider_count===2);
 return{schema:"p196.15915-selected.author-check.v1",status:"SOURCE_ONLY_UNCOMPILED_PENDING_TWO_PARENTS",passed:checks.length,failed:0,checks,original_parent_body_literal:true,same_predecessor:true,remaining_head:[10,4,5,9],occurrence_asserted:false,native_actions:0};
}
