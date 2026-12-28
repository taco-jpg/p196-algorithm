function tenThirteenSeventeenCellEvidence(){
 const cell=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 const groups={third_seventeen:[],first_fourth:[],second_fourth:[],third_fourth:[]},failures=[];
 for(let x=0;x<=18;x++)for(const a of[0,1])for(const b of[0,1]){
  if(cell(x,0,1,17,a,b)){groups.third_seventeen.push([x,a,b]);if(x!==18||a!==1||b!==1)failures.push(["third17",x,a,b]);}
  for(const c of[0,1]){
   if(cell(x,1,1,1+9*c,a,b)){groups.first_fourth.push([x,c,a,b]);if(x!==10+4*c||a!==1||b!==c)failures.push(["firstfourth",x,c,a,b]);}
   if(cell(x,0,1,10+4*c,a,b)){groups.second_fourth.push([x,c,a,b]);if(x!==15+2*c||a!==1||b!==0)failures.push(["secondfourth",x,c,a,b]);}
   if(cell(x,1,0,15+2*c,a,b)){groups.third_fourth.push([x,c,a,b]);if(x!==7+c||a!==0||b!==0)failures.push(["thirdfourth",x,c,a,b]);}
  }
 }
 return{scope:"Only four new bounded paired-cell implications. Both c values are retained before the actual terminal lower bound. No graph or orbit census.",groups,failures,native_acceptance:false,new_graph_census:false};
}

function checkTenThirteenSeventeen(I,H){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),P=JSON.parse(I.api_file),G=JSON.parse(I.supplier_genuine),S=I.source,A=I.audit;
 const ds=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const e=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,e<0?s.length:e).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()+"\n"};});};
 const D=ds(S),pub=D.filter(x=>!x.private),fq=I.module+"."+I.name,r=pub[0].full.slice(("theorem "+I.name).length,pub[0].full.indexOf(":=")),b=pub[0].full.slice(pub[0].full.indexOf(":="));
 add("one complete public endpoint",pub.length===1&&pub[0].name===I.name);
 for(const [label,text,pin]of[["source",S,I.source_pin],["audit",A,I.audit_pin]])add(label+" complete byte/hash pin",eq(H(text),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
 add("full source/audit raw type exact",r===I.raw_type&&r===A.slice(A.indexOf("example")+7,A.indexOf(":= by"))&&H(r).bytes===2461);
 for(const k of["raw_public_types","raw_expanded_types"])add(k+" complete",eq(P[k],{[fq]:r}));
 for(const k of["full_public_types","full_expanded_types"])add(k+" complete",eq(P[k],{[fq]:r.trim()}));
 const call=A.match(/\n  exact ([^\n]+)/)[1].trim().split(/\s+/);
 add("eleven complete caller arguments",call[0]===fq&&eq(call.slice(1),I.callers)&&I.callers.length===11&&P.explicit_argument_counts[fq]===11&&eq(P.argument_order[fq],I.callers));
 add("whole inventory counts",P.full_type_count===1&&P.full_endpoint_count===1&&P.explicit_imported_types===1);
 add("exact imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 add("strict implicit setting",S.includes("set_option autoImplicit false"));
 add("no proof bypass",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|norm_num)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .+$/gm,"")));
 add("full axiom requests",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 for(const donor of I.dependencies.literal_donors){const dd=ds(I[donor.label]);for(const n of donor.names)add("literal "+n,D.find(x=>x.name===n)?.full===dd.find(x=>x.name===n)?.full);}
 add("nineteen donor bodies without new credit",I.dependencies.literal_donors.reduce((s,d)=>s+d.count,0)===19&&I.dependencies.literal_donors.every(d=>!d.new_credit&&!d.imported));
 const T=I.dependencies.direct_imports[2],sn=T.consumed_endpoint.split(".").at(-1),sd=ds(I.supplier_source).find(d=>d.name===sn),tr=sd.full.slice(("theorem "+sn).length,sd.full.indexOf(":="));
 add("complete consumed T14 type",tr===T.complete_raw_type);
 add("complete consumed T14 audit",I.supplier_audit.includes("example"+tr+":=\n  "+T.consumed_endpoint+"\n    "+T.callers.join(" ")));
 add("current genuine full four supplier maps",G.raw_public_types[T.consumed_endpoint]===tr&&G.raw_expanded_types[T.consumed_endpoint]===tr&&G.full_public_types[T.consumed_endpoint]===tr.trim()&&G.full_expanded_types[T.consumed_endpoint]===tr.trim());
 add("exact supplier source/audit pins",H(I.supplier_source).git_blob===G.source.git_blob&&H(I.supplier_audit).git_blob===G.audit.git_blob);
 add("supplier remains native pending",!T.native_acceptance&&!G.native_acceptance);
 for(const [row,clock,target,i]of[["p","(k-1)","d",0],["q","((k-1)-1)","p",1],["r","(((k-1)-1)-1)","q",2]]){
  const q=I.profile_specifications[i],proof=D.find(d=>d.name===q.name).full;
  add(row+" same canonical clock",r.includes("Canonical (orbit 196 "+clock+") "+row+" W"));
  add(row+" full width and actual join",r.includes("Admissible W (columnSum "+row+" W)")&&r.includes("carry (columnSum "+row+" W) W = 0")&&r.includes("nextWidth (columnSum "+row+" W) W = W")&&r.includes("nextColumns (columnSum "+row+" W) W i = columnSum "+target+" W i"));
  add(row+" complete exterior/carry vectors",r.includes(q.prefix)&&r.includes(q.low)&&r.includes(q.high));
  add(row+" growing branch excluded",proof.includes("exact "+q.growth)&&proof.includes("have hng : carry p L = 0"));
  add(row+" same c in fourth cell",proof.includes(q.fourth.name+" (p 3) c")&&proof.includes("hc hcell3"));
 }
 add("three actual predecessor calls",b.includes("actual_predecessor k W d hk hcanon hW")&&b.includes("actual_predecessor (k-1) W p hkP hcanP hW")&&b.includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
 add("three exact nongrowing width equalities",["P","Q","R"].every(n=>b.includes("simpa only [nextWidth,if_pos hng"+n+"]")));
 add("three full witness tuples returned",["P","Q","R"].every(n=>b.includes("hcan"+n+",ha"+n+",hng"+n+",hnext"+n+",hjoin"+n+",hpre"+n+",hlow"+n+",hhigh"+n)));
 add("all strict clock inequalities",r.includes("(k-1) < k")&&r.includes("((k-1)-1) < (k-1)")&&r.includes("(((k-1)-1)-1) < ((k-1)-1)"));
 add("T14 bound on SAME terminal r",b.includes("ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight (((k-1)-1)-1) W r hcanR hW"));
 add("c selected only after actual lower bound",b.indexOf("have hc1 : c = 1")>b.indexOf("have hbound :=")&&b.includes("have hlast : columnSum r W 3 = 7+c"));
 add("selected c and exact fourth retained",r.includes("c = 1 ∧ 0 < k")&&r.includes("[1,6,14,7+c]")&&r.includes("columnSum r W 3 = 8"));
 add("no terminal contradiction asserted",!r.includes("False"));
 const E=tenThirteenSeventeenCellEvidence();
 add("new cell evidence reproduced",eq(E,I.scalar_evidence));
 add("four scalar groups and zero defects",eq(Object.values(E.groups).map(x=>x.length),[1,2,2,2])&&E.failures.length===0);
 add("both c values in every fourth cell",["first_fourth","second_fourth","third_fourth"].every(k=>eq(E.groups[k].map(x=>x[1]),[0,1])));
 const F={[I.dependencies.direct_imports[0].module]:I.foundation_source,[I.dependencies.direct_imports[1].module]:I.prefix_source,utility_source:I.utility_source,obstruction_source:I.obstruction_source,normalized_scalar_source:I.normalized_scalar_source,supplier_source:I.supplier_source,supplier_audit:I.supplier_audit,supplier_genuine:I.supplier_genuine};
 add("eight complete ordinary leaf bindings",I.dependency_bindings.length===8&&I.dependency_bindings.every(d=>H(F[d.key]).git_blob===d.entry.sha));
 add("no native/independent acceptance",!I.native_acceptance&&!I.lean_execution&&!I.independent_review&&!P.native_acceptance);
 add("whole-family and terminal cuts remain open",!I.terminal_impossibility_claim&&!I.whole_high_second_exclusion&&!I.uniform_exclusion&&!I.orbit_occurrence_claim&&!I.new_graph_census);
 return{schema:"p196-author-source-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census:false};
}
