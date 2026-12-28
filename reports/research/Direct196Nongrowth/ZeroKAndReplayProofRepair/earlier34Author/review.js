function reviewEarlier34(input){
 const {H,U}=new Function(input.utilities+"return{H,U};")(),checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail}),norm=s=>s.replace(/\s+/g," ").trim();
 const name="earlier_eighteen_following_zero_k_profiles",parent="earlier_eleven_previous_fourteen_forced",supplier="growing_previous_eighteen_zero_k_profiles";
 const s=U.signature(input.source,name),p=U.signature(input.parent,parent),a=U.signature(input.audit,"audit_"+name),q=U.signature(input.supplier21,supplier),d=U.decl(input.source,name),body=d.slice(d.indexOf(":= by")+5);
 check("exact source",H.textPin(input.source).git_blob==="d8b9d8dda80bc02b525b8a0b8decfe6bf80607e4");
 check("exact audit",H.textPin(input.audit).git_blob==="dd6490c536d72396b00cb61cba624a2b840766f5");
 check("exact parent31",H.textPin(input.parent).git_blob==="8342aab6b24818dd47c57b12e4bf8c6d0d450258");
 check("exact supplier21R1",H.textPin(input.supplier21).git_blob==="ba0b00b770aa8c3c8933c92198be2b9750637a61");
 check("full34 names",s.names.length===34,s.names);
 check("all31 names retained",JSON.stringify(s.names.slice(0,31))===JSON.stringify(p.names));
 check("all31 caller groups retained",norm(s.groups.slice(0,-3).join(" "))===norm(p.groups.join(" ")));
 check("explicit middle maps",norm(s.groups.at(-3))==="(hNextMiddleMaps : nextColumns j (N+1) (i+1)=c (i+1) ∧ nextColumns c (N+1) (i+1)=b (i+1))");
 check("explicit later room",norm(s.groups.at(-2))==="(hLaterRoom : i+2<N)");
 check("explicit later same maps",norm(s.groups.at(-1))==="(hLaterMaps : nextColumns m N (i+2)=k (i+2) ∧ nextColumns k (N+1) (i+2)=j (i+2))");
 let dep=0,end=-1;const ret=s.returnType.trim();for(let i=0;i<ret.length;i++){if(ret[i]==="(")dep++;else if(ret[i]===")")dep--;if(dep===0){end=i;break;}}
 check("whole31 return retained",ret[0]==="("&&norm(ret.slice(1,end))===norm(p.returnType));
 check("exact conditional result",norm(ret.slice(end+1))==="∧ ("+norm(input.consequence)+")");
 check("zeroK premise is returned implication",norm(input.consequence).startsWith("backCarry k (N+1) (i+1)=0 →"));
 check("imported audit full type",norm(a.binderText)===norm(s.binderText)&&norm(a.returnType)===norm(s.returnType));
 check("audit34 application",input.audit.includes(name+" "+s.names.join(" ")));
 check("parent31 call",norm(body).includes(parent+" "+p.names.join(" ")));
 check("whole parent retained in proof",body.includes("refine ⟨hParent,?_⟩\n  intro hZero"));
 check("all11 parent rows split",body.includes("rcases hParent.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> omega"));
 check("supplier21 full domain",q.names.length===21,q.names);
 check("exact21 next-index call",norm(body).includes(supplier+" m k j c b N (i+1) hm hk hj hc hb ⟨by omega,hNextRoom⟩ hGrowth.1 ⟨hNG.1,hNG.2.1,hNG.2.2.1⟩ ⟨hNextMaps.1,hNextMaps.2,hNextMiddleMaps.1,hNextMiddleMaps.2⟩ hPreviousNext hLowNext ⟨hZero,hPhase⟩ (by omega) hLaterSame"));
 check("preceding M18 and back1 projections",body.includes("exact ⟨hCore.2.1,hCore.2.2.2.2.1⟩"));
 check("ordinary1100 projections",norm(body).includes("⟨hCore.2.2.2.1,hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1,hCore.2.2.2.2.2.2.2.1⟩"));
 check("Nat subtraction transport",body.includes("have hIndex : (i+1)-1=i := by omega"));
 check("later addition transport",(body.match(/simpa only \[Nat\.add_assoc\]/g)||[]).length===2);
 const rows=input.groups.filter(g=>g.tuple[1]===18&&g.tuple[20]===0);
 check("exact two relevant parent rows",rows.length===2,rows.map(g=>g.tuple));
 check("both reflected phases supplied",rows.every(g=>{const a=g.tuple;return (a[21]===1&&a[22]===1&&a[23]===0)||a[21]===0;}));
 check("all31 ordinary current consequences",rows.every(g=>[g.tuple[14],g.tuple[16],g.tuple[17],g.tuple[18]].join(",")==="1,1,0,0"));
 const clean=input.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no holes new axioms or unsafe tactic",!/^\s*(axiom|opaque)\b|\b(sorry|admit|by_contra)\b/m.test(clean));
 check("no raw scalar reproof",!clean.includes("private theorem"));
 const findings=[
 "The original31 caller domain and whole conclusion are retained.",
 "Three additional generic hypotheses supply only the missing next middle maps and further room/maps.",
 "Zero current reflected K at the following index is a returned conditional premise.",
 "Exactly two of the seven M18 parent profiles meet that premise.",
 "Their actual reflected J/C/B data supply the full21 alternative without extra assumptions.",
 "All five functions, widths, nongrowth inputs and grouped maps are passed to the exact21R1.",
 "Ordinary1100 and previousM18/back1 are projections of the same parent result.",
 "Nat predecessor and two-successor notation are transported explicitly.",
 "The five nonzero followingKback profiles remain unrestricted by the new implication.",
 "No parent source/enum/native review is replayed; native validation remains pending."
 ];
 return{schema:"p196-earlier34-author-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL",checks,findings,counts:{checks:checks.length,findings:findings.length,supplier_operands:52,audit_operands:34},native:null,source_edits:0,audit_edits:0};
}