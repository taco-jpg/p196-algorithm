return function(T,pins,H){
 const checks=[];const ck=(name,v)=>checks.push({name,pass:!!v});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim(),imp=s=>[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const tail=s.slice(m.index);const e=/\n(?:private )?(?:theorem|def|macro|end|#print)\b/.exec(tail.slice(1));return(e?tail.slice(0,e.index+1):tail).trim();}
 const src=T.source,full=T.full,ia=T.imported,p=JSON.parse(T.plan),old=JSON.parse(T.parentPlan),cs=JSON.parse(T.contracts).contracts;
 const M="P196.Direct196Overflow.BFiveNineTenFifteenNineNineNeutralCZeroSeventh",N=M.slice(5),P="P196.Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated",target=p.targets[0];
 for(const k in pins)ck("pin "+k,eq(H.pin(T[k]),pins[k]));
 ck("source imports",eq(imp(src),["Lean",P,"P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));ck("full/imported imports",eq(imp(full),[M])&&eq(imp(ia),[M]));
 for(const [k,f] of [["source","source"],["full","audit"],["imported","imported_audit"],["contracts","contracts"]])ck("target "+k,eq(target[f],pins[k]));
 ck("module",target.module===M&&src.includes("namespace "+N+"\n")&&src.trimEnd().endsWith("end "+N));
 ck("no forbidden proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test((src+full+ia).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ck("autoImplicit and async false",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 ck("3 theorems 2 definitions",cs.filter(x=>x.kind==="theorem").length===3&&cs.filter(x=>x.kind==="definition").length===2);
 for(const c of cs){const name=c.name.split(".").pop(),d=decl(src,name);if(c.kind==="theorem"){ck("signature "+name,ws(d.slice(d.indexOf(name)+name.length,d.indexOf(":=")))===ws(c.header));ck("full application "+name,ws(full).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));}else{ck("definition body "+name,ws(d.slice(d.indexOf(":=")+2))===ws(c.body));ck("full body "+name,ws(full).includes(ws(c.name+" "+c.arguments+" = ("+c.body+") := rfl")));}ck("imported query "+name,ia.includes("#print axioms "+c.name));}
 const q=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1].split(".").pop());
 ck("five identical stage queries",q(src).length===5&&eq(q(src),q(full))&&eq(q(src),q(ia)));ck("query contract",eq(target.stage_query_counts,[5,0,5,5]));
 const op="TwoFourteenFourteenSeventeenNineNeutralEliminatedAt",np="TwoFourteenFourteenSeventeenNineNeutralCZeroSeventhAt",oc="FiveNineTenFifteenNineNineNeutralEliminatedAt",nc="FiveNineTenFifteenNineNineNeutralCZeroSeventhAt";
 const extra=" ∧ (c=0 → wordPrefix (columnSum e n) 7=[1,7,7,8,14,11,columnSum e n 6] ∧ 9≤columnSum e n 6 ∧ columnSum e n 6≤14)";
 ck("whole parent retained plus only new seventh guard",ws(decl(src,np))===ws(decl(T.parent,op).replace(op,np)+extra));
 ck("whole outer retained",ws(decl(src,nc))===ws(decl(T.parent,oc).replaceAll(oc,nc).replaceAll(op,np)));
 const b=decl(src,"seventh_bounds"),r=decl(src,"refine_parent");
 const needles=[
 ["bound correct rows",b,"(adP : Admissible n p) (adR : Admissible n r)"],
 ["bound exact reflected hypotheses",b,"(farR : carry r (n-6)=1) (farP : carry p (n-6)=0)"],
 ["bound exact image",b,"(image : nextColumns r n 6=p 6)"],
 ["bound ng_cell args",b,"reuseCZeroSeventhTen[ng_cell] r n 6 1 1 (p 6) adR (by omega) zeroR lowR farR image"],
 ["reflected successor quotient",b,"(folded_carry_transition p n 6 (by omega) adP.2.2.2.1).2"],
 ["outer far substitution",b,"rw [farP] at parentReverse"],
 ["successor upper",b,"have parentBound : p 6≤9 := by omega"],
 ["bound 9..14",b,"9≤r 6 ∧ r 6≤14 := by"],
 ["refine retains outer premise",r,"(farD : carry (columnSum d n) (n-6)=0)"],
 ["uses original forced bit",r,"have aOne : a=1 := zeroForcesOne cZero"],
 ["same row low",r,"have low : carry (columnSum e n) 6=1 := by omega"],
 ["same row reflected",r,"have high : carry (columnSum e n) (n-6)=1 := by omega"],
 ["bound invocation all guards",r,"seventh_bounds n (columnSum d n) (columnSum e n) room adD ad zero low high farD (maps 6 (by omega))"],
 ["prefix six uses a1",r,"simpa [aOne] using source6"],
 ["prefix seven retains six values",r,"rw [e0,e1,e2,e3,e4,e5]"],
 ["outer calls refine with own far6",decl(src,"five_nine_ten_fifteen_nine_nine_neutral_czero_seventh_of_history"),"refine_parent (t-1) n c e d (by omega) ad far6 earlier"],
 ["parent projection only new field",decl(src,"parent_original"),"bitLower,zeroForcesOne,_seventh"],
 ["outer projection same rows",decl(src,"neutral_czero_seventh_original"),"parent_original (t-1) n c e d earlier"],
 ["actual original six arguments",decl(src,"actual_five_nine_ten_fifteen_nine_nine_neutral_czero_seventh"),"actual_five_nine_ten_fifteen_nine_nine_neutral_eliminated t n d room can head"],
 ["ng_cell original signature",decl(T.ngProvider,"ng_cell"),"(p : Nat → Nat) (L i lo hi y : Nat) (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0) (hl : carry p i = lo) (hh : carry p (L-i) = hi) (hy : nextColumns p L i = y)"],
 ["NgCell original equation",decl(T.ngProvider,"NgCell"),"x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b"],
 ["folded original index",decl(T.foundation,"folded_carry_transition"),"carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"]];
 for(const[name,hay,needle]of needles)ck(name,ws(hay).includes(ws(needle)));
 ck("private supplier original",src.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&src.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 ck("ng provider exact",p.providers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].source.git_blob===pins.ngProvider.git_blob);ck("foundation exact",p.providers["P196.Foundations.LychrelDigitSums"].source.git_blob===pins.foundation.git_blob);
 ck("sole omitted accepted row",eq(Object.keys(old.providers).filter(x=>!(x in p.providers)),["P196.Actual196FiveFamilyFinalFReuse"]));ck("omitted row retained as metadata",eq(p.omitted_unreachable_original_rows["P196.Actual196FiveFamilyFinalFReuse"],old.providers["P196.Actual196FiveFamilyFinalFReuse"]));
 for(const[m,row]of Object.entries(p.providers))ck("literal accepted "+m,eq(row,old.providers[m]));
 for(const[m,row]of Object.entries(old.pending_providers))ck("literal pending "+m,eq(row,p.pending_providers[m]));
 ck("sole added pending parent",eq(Object.keys(p.pending_providers).filter(x=>!(x in old.pending_providers)),[P]));
 ck("parent target preserved",["source","audit","imported_audit","status","object","imports","theorem_endpoints","definition_endpoints"].every(k=>eq(old.targets[0][k],p.pending_providers[P][k])));
 const all={...p.providers,...p.pending_providers,[M]:target},g=p.graph,mods=Object.keys(g),order=p.topological_order,pos=new Map(order.map((x,i)=>[x,i]));
 ck("graph all rows",eq(mods.slice().sort(),Object.keys(all).sort()));ck("graph import equality",mods.every(m=>eq(g[m],all[m].imports)));ck("topological nodes once",order.length===mods.length&&new Set(order).size===mods.length&&order.every(m=>m in g));
 let edges=0,missing=0,wrong=0;for(const m of mods)for(const d of g[m])if(d.startsWith("P196.")){edges++;if(!(d in g))missing++;if(!(pos.get(d)<pos.get(m)))wrong++;}
 ck("closed imports",missing===0);ck("acyclic imports",wrong===0);const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of g[m]||[])if(d.startsWith("P196."))visit(d);}visit(M);ck("every node reachable",seen.size===mods.length);
 ck("153accepted21pending1target",Object.keys(p.providers).length===153&&Object.keys(p.pending_providers).length===21&&p.targets.length===1);ck("175nodes271edges",mods.length===175&&edges===271&&p.node_count===175&&p.project_import_edges===271);
 ck("pending objects absent",Object.values(p.pending_providers).every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"&&x.object===null)&&target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED");
 ck("no native or provider replay",p.native_invocations===0&&p.accepted_provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
 return{schema:"p196-czero-seventh-distinct-source-peer-result-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
};
