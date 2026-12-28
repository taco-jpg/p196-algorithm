function checkCycleEdge(I,U){
 const R=[],add=(id,p)=>R.push({id,pass:!!p}),get=k=>I.pool[I.roles[k]].body,s=get("source"),a=get("audit"),m=JSON.parse(get("map"));
 for(const[sha,v]of Object.entries(I.pool))U.assertIdentity(U.rawIdentity(U.utf8Encode(v.body)),v.record,sha);
 add("complete21bodycustody",Object.keys(I.pool).length===21);
 add("full9typeaudit",s.includes(m.literal_header+" : False := by")&&a.includes(m.literal_header+" : False :=")&&a.includes("n t hn ht d L hd hL hWord"));
 add("width8andtwoactualwidths",["change q 0 = q 4 at hs","change q 1 = q 4 at hs","change q 2 = q 4 at hs","K L 7 hL8 hWidthB","M K 6 hK7 hWidthC"].every(x=>s.includes(x)));
 add("twoactualclocks",["canonical_exists (orbit n (t - 1))","canonical_exists (orbit n (t - 2))","(t - 1) - 1 = t - 2","rw [hTwo]"].every(x=>s.includes(x)));
 const P=JSON.parse(get("saved_projection"));add("saveduniqueZrow",JSON.stringify(P.rows.find(r=>JSON.stringify(r.target)==="[10,15,5,0,0]").predecessors)==="[[5,7,12,9,9]]"&&s.includes("rw [hOutWord,saved_closing_predecessors] at hMem"));
 add("samecorecontradiction",s.includes(m.core_call)&&s.includes("exact hNoClosing ((hMapB 3 h3L).trans hz3)"));
 const V=JSON.parse(get("inverse"));let ok=V.pairs===2&&V.stages_count===2&&V.positions===2&&Object.keys(V.bodies).length===3;for(const t of V.stages){const b=V.bodies[t.before].body,c=V.bodies[t.after].body,p=t.span;ok=ok&&b.slice(0,p.start)+p.to+b.slice(p.start+p.from.length)===c&&c.slice(0,p.start)+p.from+c.slice(p.start+p.to.length)===b;}add("completeinverse",ok);
 const B=JSON.parse(get("chain_boundary"));add("threeunresolvedretained",JSON.stringify(B.remaining_unranked)==="[[10,6,14,0,0],[10,6,14,9,9],[10,15,14,9,9]]"&&B.not_claimed.includes("No rank forW orB9."));
 return{status:R.every(x=>x.pass)?"PASS":"FAIL",observations:R,total:R.length,passed:R.filter(x=>x.pass).length,failed:R.filter(x=>!x.pass),new_invocations:1,native_or_inverse_or_rank_execution:0,ancestor_replay:0};
}