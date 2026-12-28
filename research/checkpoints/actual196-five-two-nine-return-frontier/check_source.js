function fiveTwoNineReturnEvidence(){
 const third=[],fourth=[],terminal=[],failures=[];
 const cell=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(let x=0;x<=18;x++)for(const a of[0,1])for(const b of[0,1]){
  if(cell(x,1,0,9,a,b)){third.push([x,a,b]);if(x!==4+5*a||b!==0)failures.push({kind:"third",x,a,b});}
  for(const v of[0,1]){
   if(cell(x,1,0,2+7*v,a,b)){terminal.push([x,v,a,b]);if(x!==4*v+5*a||b!==1-v||a>v)failures.push({kind:"terminal",x,v,a,b});}
   for(const z of[0,1])if(cell(x,z,0,4+14*v,a,b)){fourth.push([x,v,z,a,b]);if(x!==2+7*v-z||a!==0||b!==z)failures.push({kind:"fourth",x,v,z,a,b});}
  }
 }
 return{scope:"Only the three corrected bounded paired-cell equations. Both former false wrap exclusions remain in the recorded solutions; no inverse graph or orbit census.",third_wrap_rows:third,fourth_rows:fourth,terminal_fourth_rows:terminal,terminal_survivors_after_actual_lower_bound:terminal.filter(r=>r[0]>=7),failures,native_acceptance:false};
}

function checkFiveTwoNineReturn(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,P=JSON.parse(I.api_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),ar=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("complete source pin",same(H(S),I.source_pin)&&same(P.source,I.source_pin));
 add("complete expanded audit pin",same(H(A),I.audit_pin)&&same(P.audit,I.audit_pin));
 add("one complete endpoint",same(ps.map(d=>d.name),I.names)&&ps.length===1&&P.full_type_count===1&&P.full_endpoint_count===1&&P.explicit_imported_types===1);
 add("whole source and expanded raw1906 type",same(raw,I.raw_types)&&same(raw,ar)&&H(raw[0]).bytes===1906);
 const fq=I.module+"."+I.names[0];
 for(const key of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add(key,P[key][fq]===(key.startsWith("raw_")?raw[0]:raw[0].trim()));
 add("complete eleven imported callers",A.includes("example"+raw[0]+":= by\n  exact "+fq+" "+I.callers[0].join(" ")+"\n")&&P.explicit_argument_counts[fq]===11&&same(P.argument_order[fq],I.callers[0]));
 add("source and audit axiom commands",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 add("no holes or unchecked mechanisms in new source",!/^\s*(axiom|constant)\b/m.test(S)&&! /\b(sorry|admit|native_decide|implemented_by|unsafe|norm_num)\b/.test(S));
 add("exact Foundation Prefix and bound imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 const ud=decls(I.utility_source),fd=decls(I.failed_draft_source);
 add("whole utility donor pin",same(H(I.utility_source),I.dependencies.literal_utilities.hash));
 for(const n of I.dependencies.literal_utilities.names)add("literal utility "+n,ds.find(d=>d.name===n)?.full.trimEnd()===ud.find(d=>d.name===n)?.full.trimEnd());
 add("whole failed draft pin",same(H(I.failed_draft_source),I.dependencies.failed_draft_reuse.hash));
 for(const n of I.dependencies.failed_draft_reuse.reused_valid_components)add("literal inspected private donor "+n,ds.find(d=>d.name===n)?.full.trimEnd()===fd.find(d=>d.name===n)?.full.trimEnd());
 add("failed claims excluded and donor not imported",!/^import .*Universal/m.test(S)&&!ds.some(d=>["incoming_five_two_nine_four_profile","actual196_one_six_fifteen_small_fourth_impossible"].includes(d.name))&&I.dependencies.failed_draft_reuse.imported===false);
 add("whole accepted Foundation pin",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole accepted Prefix pin",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 const B=I.dependencies.direct_imports[2],bd=decls(I.bound_source),bn=B.consumed_endpoint.split(".").pop(),bdecl=bd.find(d=>d.name===bn),br=bdecl.full.slice(("theorem "+bn).length,bdecl.full.indexOf(":="));
 add("whole corrected bound source and original audit",same(H(I.bound_source),B.source)&&same(H(I.bound_audit),B.audit));
 add("complete211-byte actual bound interface",br===B.complete_consumed_raw_type&&H(br).bytes===211&&I.bound_audit.includes("example"+br+":= by\n  exact "+B.consumed_endpoint+" "+B.callers.join(" ")+"\n"));
 const G=JSON.parse(I.bound_genuine);
 add("whole genuine bound report pinned",same(H(I.bound_genuine),B.genuine_review.hash));
 add("corrected source and original audit authorities preserved",G.reviewed_commit===B.source_core&&G.source_origin===B.source_core&&G.audit_origin===B.original_audit_core);
 add("genuine bound status separate from native",G.checks_passed===86&&G.checks_failed===0&&G.native_acceptance===false&&G.schema==="p196-independent-source-api-review-v1");
 const pub=ps[0].full;
 add("actual current input and bit preserved",raw[0].includes("Canonical (orbit 196 k) d W")&&raw[0].includes("(hW : 5 ≤ W) (hv : v ≤ 1)")&&raw[0].includes("4+14*v"));
 add("same first canonical predecessor and complete join",raw[0].includes("Canonical (orbit 196 (k-1)) p W")&&raw[0].includes("nextColumns (columnSum p W) W i = columnSum d W i"));
 add("corrected first profile retains third4/9 and correlated fourth",raw[0].includes("[2,11,4+5*s,2+7*v-s]")&&raw[0].includes("[0,0,1,s,0]")&&raw[0].includes("[0,1,0,0,s]"));
 add("first s1 port exposes exact one-or-eight fourth",raw[0].includes("[2,11,9,1+7*v]"));
 add("s0 branch retains actual bit selector and earlier clock",raw[0].includes("s = 0 ∧ v = 1 ∧ ((k-1)-1) < (k-1)"));
 add("same second canonical row complete join",raw[0].includes("Canonical (orbit 196 ((k-1)-1)) q W")&&raw[0].includes("nextColumns (columnSum q W) W i = columnSum p W i"));
 add("terminal surviving profile and both carry sides",raw[0].includes("[1,5,12,9]")&&raw[0].includes("[0,0,0,1,1]")&&raw[0].includes("[0,0,1,0,0]"));
 add("both unchanged actual widths follow nextWidth",pub.includes("simpa only [nextWidth,if_pos hngP] using hnextP")&&pub.includes("simpa only [nextWidth,if_pos hngQ] using hnextQ"));
 add("actual lower bound applied to SAME terminal q",pub.includes("((k-1)-1) W q hcanQ hW hq0 hq1 hq2"));
 add("both selected terminal bits follow bound rather than assumption",pub.includes("have hv1 : v = 1 := by omega")&&pub.includes("have ha1 : a = 1 := by omega"));
 add("s1 arithmetic normalized without deleting wrap",pub.includes("have hthird : 4+5*s = 9 := by omega")&&pub.includes("simpa only [hthird,hfourth] using hpreP"));
 const E=fiveTwoNineReturnEvidence();
 add("whole narrow scalar reproduction",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("third cell keeps both false-draft wrap alternatives",same(E.third_wrap_rows,[[4,0,0],[9,1,0]]));
 add("all four correlated fourth cells retained",same(E.fourth_rows,[[1,0,1,0,1],[2,0,0,0,0],[8,1,1,0,1],[9,1,0,0,0]]));
 add("all three terminal cells kept before actual cap",same(E.terminal_fourth_rows,[[0,0,0,1],[4,1,0,0],[9,1,1,0]]));
 add("actual lower bound leaves only terminal9",same(E.terminal_survivors_after_actual_lower_bound,[[9,1,1,0]]));
 add("native and global scope remain explicit",P.native_acceptance===false&&I.native_acceptance===false&&I.lean_execution===false&&I.full_B_exclusion===false&&I.orbit_occurrence_claim===false);
 return{schema:"p196-author-source-checks-v1",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census_executions:0};
}
