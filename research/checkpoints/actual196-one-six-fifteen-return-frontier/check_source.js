function oneSixFifteenSplitEvidence(){
 const third=[],zero=[],one=[],failures=[];
 const cell=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(let x=0;x<=18;x++)for(const a of[0,1])for(const b of[0,1]){
  if(cell(x,0,1,9,a,b)){third.push([x,a,b]);if(x!==9+5*a||b!==1)failures.push({kind:"third",x,a,b});}
  for(const j of[0,1]){
   if(cell(x,0,1,16+j,a,b)){zero.push([x,j,a,b]);if(x!==18||a!==1||b!==j)failures.push({kind:"low0",x,j,a,b});}
   if(cell(x,1,1,16+j,a,b)){one.push([x,j,a,b]);if(x!==17+j||a!==1||b!==1-j)failures.push({kind:"low1",x,j,a,b});}
  }
 }
 return{scope:"Only the corrected third9/14 split and its two adjacent fourth-cell equations. Other proof bodies are reused, not recounted as new scalar work.",third_wrap_rows:third,low_zero_fourth_rows:zero,low_one_fourth_rows:one,failures,native_acceptance:false,new_graph_census:false};
}

function checkOneSixFifteenReturn(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,P=JSON.parse(I.api_file),X=JSON.parse(I.correction_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>({name:m[3],private:!!m[1],full:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index)).trimEnd()+"\n"}));};
 const ds=decls(S),pub=ds.filter(d=>!d.private),raw=pub.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),ar=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index))),fd=decls(I.failed_draft_source),ud=decls(I.utility_source),R=I.dependencies.direct_imports[2];
 add("whole source pin",same(H(S),I.source_pin)&&same(P.source,I.source_pin));
 add("whole expanded audit pin",same(H(A),I.audit_pin)&&same(P.audit,I.audit_pin));
 add("one complete9657-byte source and audit type",same(pub.map(d=>d.name),I.names)&&same(raw,I.raw_types)&&same(raw,ar)&&H(raw[0]).bytes===9657&&P.full_type_count===1&&P.full_endpoint_count===1&&P.explicit_imported_types===1);
 const fq=I.module+"."+I.names[0];
 for(const key of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add(key,P[key][fq]===(key.startsWith("raw_")?raw[0]:raw[0].trim()));
 add("complete eleven imported callers",P.explicit_argument_counts[fq]===11&&same(P.argument_order[fq],I.callers[0])&&A.includes("example"+raw[0]+":= by\n  exact "+fq+" "+I.callers[0].join(" ")+"\n"));
 add("both axiom commands",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 add("no holes or unchecked mechanisms",!/^\s*(axiom|constant)\b/m.test(S)&&!/\b(sorry|admit|native_decide|implemented_by|unsafe|norm_num)\b/.test(S));
 add("exact direct imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 add("whole utility donor",same(H(I.utility_source),I.dependencies.literal_utilities.hash));
 for(const n of I.dependencies.literal_utilities.names)add("literal utility "+n,ds.find(d=>d.name===n)?.full.trimEnd()===ud.find(d=>d.name===n)?.full.trimEnd());
 add("whole excluded failed draft",same(H(I.failed_draft_source),I.dependencies.failed_draft_reuse.hash));
 for(const n of I.dependencies.failed_draft_reuse.reused_valid_components)add("literal inspected donor "+n,ds.find(d=>d.name===n)?.full.trimEnd()===fd.find(d=>d.name===n)?.full.trimEnd());
 const F=I.dependencies.one_std_only_repair,old=fd.find(d=>d.name===F.name).full;
 add("exact Std-only width-helper repair",old.split(F.before).length===2&&old.replace(F.before,F.after).trimEnd()===ds.find(d=>d.name===F.name).full.trimEnd());
 add("thirty literal declarations",I.dependencies.literal_declaration_count===30&&I.dependencies.literal_utilities.names.length+I.dependencies.failed_draft_reuse.reused_valid_components.length===30);
 add("whole Foundation input",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole Prefix input",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 add("complete return supplier source and audit",same(H(I.return_source),R.source)&&same(H(I.return_audit),R.audit));
 const rn=R.consumed_endpoint.split(".").pop(),rd=decls(I.return_source).find(d=>d.name===rn),rr=rd.full.slice(("theorem "+rn).length,rd.full.indexOf(":="));
 add("whole1906-byte supplier interface",rr===R.complete_consumed_raw_type&&H(rr).bytes===1906&&I.return_audit.includes("example"+rr+":= by\n  exact "+R.consumed_endpoint+" "+R.callers.join(" ")+"\n"));
 add("supplier author status not upgraded",I.return_author_checks.checks_passed===54&&I.return_author_checks.checks_failed===0&&R.genuine_review==="PENDING"&&R.native_acceptance===false);
 const b=ds.find(d=>d.name==="incoming_ten_five_nine_corrected_profile").full,p=pub[0].full;
 add("corrected split and literal preserved prefix",b.replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()===X.corrected_component.trimEnd()&&b.includes(X.preserved_prefix_proof_frame));
 add("failed unique-third and global claims excluded",!ds.some(d=>["incoming_ten_five_nine_profile","actual196_one_six_fifteen_small_fourth_impossible"].includes(d.name)));
 add("both corrected prefix and carry branches",["[5,2,9,18]","[5,2,14,17+j]","[0,0,0,0,1]","[0,0,0,1,1]","[0,0,1,1,j]","[0,0,1,1,1-j]","by_cases hl3 : carry p 3 = 0"].every(x=>b.includes(x)));
 add("complete new type saved with correction",X.complete_new_public_type===raw[0]);
 const rows=[["p1","(k-1)","(W-1)"],["p2","(k-2)","(W-1)"],["p3","(k-3)","(W-1)"],["p4","(k-4)","(W-1)"],["p5","(k-5)","(W-2)"],["p6","(k-6)","(W-2)"],["p7","(k-7)","(W-2)"]];
 for(const[r,k,w]of rows)add("same canonical row "+r,raw[0].includes("Canonical (orbit 196 "+k+") "+r+" "+w));
 const edges=[["p1","(W-1)","d","W"],["p2","(W-1)","p1","(W-1)"],["p3","(W-1)","p2","(W-1)"],["p4","(W-1)","p3","(W-1)"],["p5","(W-2)","p4","(W-1)"],["p6","(W-2)","p5","(W-2)"],["p7","(W-2)","p6","(W-2)"]];
 for(const[r,w,t,tw]of edges)add("complete actual join "+r,raw[0].includes("nextColumns (columnSum "+r+" "+w+") "+w+" i = columnSum "+t+" "+tw+" i"));
 const map={k:"(k-2)",W:"(W-1)",v:"1",d:"p2",p:"p3W",q:"p4W",s:"sW"},wrapped=rr.slice(rr.indexOf("\n    0 < k")).trimEnd().replace(/\b(k|W|v|d|p|q|s)\b/g,x=>map[x]).split("\n").map((l,i)=>i===0?l:"          "+l).join("\n");
 add("complete wrapped supplier payload under exact specialization",raw[0].includes(wrapped));
 add("both supplier calls target SAME canonical rows",p.includes("(k-2) (W-1) 1 p2 hcan2 (by omega) (by decide)")&&p.includes("(k-6) (W-2) 0 p6 hcan6 (by omega) (by decide)"));
 add("seven strict regular clocks",[1,2,3,4,5,6,7].every(n=>raw[0].includes(n===1?"(k-1) < k":"(k-"+n+") < (k-"+(n-1)+")")));
 add("j0 and aF0 guards preserved",raw[0].includes("j = 0 ∧ (k-3)")&&raw[0].includes("aF = 0 ∧ 0 < k-6"));
 add("only impossible v0 terminal branch discarded",p.includes("have hz : (0 : Nat) = 1 := h.2.1")&&p.includes("have hs7one : s7 = 1"));
 add("regular terminal and both carry sides",["[2,11,9,1]","[0,0,1,1,0]","[0,1,0,0,1]"].every(x=>raw[0].includes(x)));
 add("both wrapped terminal profiles retained",raw[0].includes("[2,11,9,1+7*1]")&&raw[0].includes("[1,5,12,9]"));
 const E=oneSixFifteenSplitEvidence();
 add("complete scalar reproduction",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("third9 and14 states",same(E.third_wrap_rows,[[9,0,1],[14,1,1]]));
 add("both low-zero fourth ports",same(E.low_zero_fourth_rows,[[18,0,1,0],[18,1,1,1]]));
 add("both low-one fourth ports",same(E.low_one_fourth_rows,[[17,0,1,1],[18,1,1,0]]));
 add("native and full-B assertions remain false",I.native_acceptance===false&&I.lean_execution===false&&P.native_acceptance===false&&I.full_B_attachment===false&&I.uniform_exclusion===false&&I.orbit_occurrence_claim===false);
 return{schema:"p196-author-source-checks-v1",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census_executions:0};
}
