return function(T,pins,H){
const out=[];const ck=(name,v)=>out.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim();function D(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:private )?(?:theorem|def|macro|end|#print)\b/.exec(t.slice(1));return(e?t.slice(0,e.index+1):t).trim();}
const s=T.source,p=JSON.parse(T.plan),old=JSON.parse(T.parentPlan),target=p.targets[0],ct=JSON.parse(T.contracts).contracts;
for(const k in pins)ck("pin "+k,eq(H.pin(T[k]),pins[k]));
for(const[k,v]of[["source","source"],["full","audit"],["imported","imported_audit"],["contracts","contracts"]])ck("target "+k,eq(target[v],pins[k]));
ck("exact imports",eq([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),target.imports));ck("no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
for(const c of ct){const n=c.name.split(".").pop(),d=D(s,n),r=d.slice(d.indexOf(n)+n.length),i=r.indexOf(":=");ck("header "+n,ws(r.slice(0,i))===ws(c.header));if(c.kind==="theorem")ck("full exact caller "+n,ws(T.full).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));else{ck("body "+n,ws(r.slice(i+2))===ws(c.body));ck("full exact definition "+n,ws(T.full).includes(ws(c.name+" "+c.arguments+" = ("+c.body+") := rfl")));}}
const queries=t=>[...t.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1].split(".").pop());ck("5 source/full/imported queries",queries(s).length===5&&eq(queries(s),queries(T.full))&&eq(queries(s),queries(T.imported)));ck("3 theorem2 predicates",ct.filter(c=>c.kind==="theorem").length===3&&ct.filter(c=>c.kind==="definition").length===2);
const op="TwoFourteenFourteenSeventeenNineNeutralCZeroSeventhAt",np="TwoFourteenFourteenSeventeenNineNeutralCOneSeventhAt",oc="FiveNineTenFifteenNineNineNeutralCZeroSeventhAt",nc="FiveNineTenFifteenNineNineNeutralCOneSeventhAt";
const suffix=" ∧ (c=1 → wordPrefix (columnSum e n) 7= [1,7,7,8,9+5*a,9+5*b,columnSum e n 6] ∧ ((a=0 ∧ 9≤columnSum e n 6 ∧ columnSum e n 6≤14) ∨ (a=1 ∧ (columnSum e n 6≤4 ∨ columnSum e n 6=9))))";
ck("whole original parent plus c1 guard",ws(D(s,np))===ws(D(T.parent,op).replace(op,np)+suffix));ck("whole original outer retained",ws(D(s,nc))===ws(D(T.parent,oc).replaceAll(oc,nc).replaceAll(op,np)));
const b=D(s,"seventh_bounds"),r=D(s,"refine_parent");
for(const [name,text,needle]of[
["same original cell",b,"reuseCOneSeventhTen[ng_cell] r n 6 b (1-a) (p 6) adR (by omega) zeroR lowR farR image"],
["P reflected zero explicit",b,"(farR : carry r (n-6)=1-a) (farP : carry p (n-6)=0)"],
["P quotient transported",b,"rw [farP] at parentReverse"],
["P6 <=9",b,"have parentBound : p 6≤9 := by omega"],
["a1 forces b1",b,"have bOne : b=1 := by omega"],
["a1 physical scalar upper9",b,"have rBound : r 6≤9 := by omega"],
["a1 split at4",b,"by_cases small : r 6≤4"],
["complete same rows to helper",r,"room abit bbit order adD ad zero low6 far6 farD (maps 6 (by omega))"],
["same head7",r,"[1,7,7,8,9+5*a,9+5*b,columnSum e n 6]"],
["preserves old c0 result",r,"bitLower,zeroForcesOne,zeroSeventh,oneSeventh"],
["outer far6 forwarded",D(s,"five_nine_ten_fifteen_nine_nine_neutral_cone_seventh_of_history"),"refine_parent (t-1) n c e d (by omega) ad far6 earlier"],
["original public actual args",D(s,"actual_five_nine_ten_fifteen_nine_nine_neutral_cone_seventh"),"actual_five_nine_ten_fifteen_nine_nine_neutral_czero_seventh t n d room can head"]])ck(name,ws(text).includes(ws(needle)));
ck("original ng_cell identity",p.providers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].source.git_blob===pins.ngProvider.git_blob);ck("original folded provider identity",p.providers["P196.Foundations.LychrelDigitSums"].source.git_blob===pins.foundation.git_blob);
ck("153 original rows byte-literal",eq(p.providers,old.providers));ck("all21 old pending rows literal",Object.entries(old.pending_providers).every(([m,v])=>eq(v,p.pending_providers[m])));ck("sole new pending is parent target",eq(p.pending_providers[old.targets[0].module],old.targets[0])&&Object.keys(p.pending_providers).length===22);
const g=p.graph,mods=Object.keys(g),rows={...p.providers,...p.pending_providers,[target.module]:target},pos=new Map(p.topological_order.map((m,i)=>[m,i]));ck("176 exact graph nodes",mods.length===176&&eq(mods.slice().sort(),Object.keys(rows).sort()));ck("graph import identity",mods.every(m=>eq(g[m],rows[m].imports)));let edges=0,bad=0;for(const m of mods)for(const d of g[m])if(d.startsWith("P196.")){edges++;if(!(d in g)||!(pos.get(d)<pos.get(m)))bad++;}ck("273 closed acyclic project edges",edges===273&&bad===0);ck("176 topology once",p.topological_order.length===176&&new Set(p.topological_order).size===176);const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of g[m]||[])if(d.startsWith("P196."))visit(d);}visit(target.module);ck("all176 reachable",seen.size===176);ck("pending remains source-only",Object.values(p.pending_providers).every(r=>r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED")&&target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED");ck("zero native replay",p.native_invocations===0&&p.accepted_provider_replays===0);
const diag=JSON.parse(T.scalar);ck("local scalar scope",diag.status==="LOCAL_SCALAR_DIAGNOSTIC_NOT_A_PHYSICAL_OR_ACTUAL_ORBIT_WITNESS");ck("57 saved scalar rows",diag.rows.length===57);ck("exact18 scalar x options",eq(diag.values,{"0,0":[9,10,11,12,13,14],"0,1":[9,10,11,12,13,14],"1,1":[0,1,2,3,4,9]}));ck("all local rows satisfy original equations",diag.rows.every(r=>r.a<=r.b&&r.A===Math.floor((r.x+r.b)/10)&&1-r.a===Math.floor((r.x+r.B)/10)&&r.y+10*(r.A+1-r.a)===2*r.x+r.b+r.B&&Math.floor((r.y+r.C)/10)===0));ck("all local rows satisfy Lean conclusion",diag.rows.every(r=>r.a===0?(9<=r.x&&r.x<=14):(r.x<=4||r.x===9)));
return{schema:"p196-c1-same-author-comparison-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};
