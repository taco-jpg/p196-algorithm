function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")();
 const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
 const compact=P.compact,eq=(a,b)=>compact(a)===compact(b);
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
 function pinned(n,o){ok("pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);}
 const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),a=P.decl(O.audit.raw,"example");
 for(const[n,o]of Object.entries(O))pinned("output-"+n,o);
 for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,parent_metadata:B.parent.metadata,foundation:B.foundation,plan:B.plan,data_code:B.data.program,data_input:B.data.input,data_report:B.data.report}))pinned(n,o);
 ok("exact-full33-domain",d.names.length===33&&d.domain===p.domain,{arguments:d.names,parent_domain:pin(p.domain)});
 ok("whole-parent-result",eq(P.prop(d.result).left.raw,p.result),pin(p.result));
 ok("literal-full33-audit",eq(a.domain,d.domain)&&eq(a.result,d.result),pin(a.header));
 ok("audit-complete-call",compact(a.body).includes(compact(B.module+"."+B.endpoint+" "+d.names.join(" "))),d.names);
 ok("parent-complete-call",compact(d.body).includes(compact(B.parent.endpoint+" "+p.names.join(" "))),p.names);
 ok("exact-new-conclusion",eq(P.prop(d.result).right.raw,B.extra),B.extra);
 let e=P.prop(B.extra),guards=[];while(e.kind==="arrow"){guards.push(compact(e.left.raw));e=e.right;}
 const expectedGuards=["f (i+2)=9","f (i+3)=14 ∨ f (i+3)=15","f (i+3)=14 → f (i+4)=2 ∨ f (i+4)=3 ∨ f (i+4)=4 ∨ f (i+4)=11 ∨ f (i+4)=12 ∨ f (i+4)=13","f (i+3)=15 → f (i+4)=2 ∨ f (i+4)=3 ∨ f (i+4)=11 ∨ f (i+4)=12","k (i+2)=10"].map(compact);
 ok("five-conclusion-side-guards",JSON.stringify(guards)===JSON.stringify(expectedGuards),guards);
 const fields=P.spine(e),expectedFields=["carry m (i+5)=backCarry m N (i+4)","m (i+4)+5=k (i+4)+9*backCarry m N (i+4)","m (i+4)=9 → m (i+3)=14 ∧ backCarry m N (i+5)=1",B.all_rows];
 ok("four-complete-new-fields",fields.length===4,fields.length);
 for(let n=0;n<expectedFields.length;n++)ok("new-field-"+n,eq(fields[n].raw,P.prop(expectedFields[n]).raw),fields[n].raw);
 ok("all-seven-row-expressions",B.row_expressions.length===7&&B.row_expressions.every(r=>compact(B.all_rows).includes(compact(r))),B.row_expressions);
 for(const n of B.helper_names)ok("literal-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
 ok("four-private-helpers-only",(O.source.raw.match(/private theorem /g)||[]).length===4,B.helper_names);
 const constraints=block(O.source.raw,"private theorem column_constraints");
 for(const n of ["carry_bounded","column_equation","output_bounded","back_column_equation"])ok("Foundation-public-"+n,B.foundation.raw.includes("theorem "+n)&&constraints.includes(n),n);
 ok("admissible-fields",constraints.includes("ha.2.2.1 i hi")&&constraints.includes("ha.2.2.2.1"),"Coefficient bound and symmetry use the retained Foundation fields.");
 const setup=new Function(B.setup_builder+";return makeSetup;")()();
 ok("exact-analytic-proof-assembly",eq(d.body,B.proof_start+setup+B.proof_end),pin(d.body));
 for(const q of ["m","k","j","c","b"]){
  const L=q==="m"?"N":"(N+1)";
  for(const[tag,idx,next]of [["p","(i+3)","(i+4)"],["n","(i+4)","(i+5)"]]){
   ok("actual-column-"+tag+"-"+q,d.body.includes("column_constraints "+q+" "+L+" "+idx+" h"+q+" (by omega)"),{row:q,index:idx,width:L});
   ok("typed-index-"+tag+"-"+q,d.body.includes("change "+q+" "+idx+"≤18 ∧ carry "+q+" "+idx+"≤1 ∧ carry "+q+" "+next+"≤1")&&d.body.includes(" at "+tag+"_"+q),{index:idx,next});
  }
 }
 for(const[q,to,map,ng]of [["k","j","hKJ","hKNG"],["j","c","hJC","hJNG"],["c","b","hCB","hCNG"],["b","f","hBF","hBNG"]])
  ok("same-ng-map-"+q,d.body.includes("nongrowing_balance "+q+" (N+1) (i+4) h"+q+" (by omega) "+ng)&&d.body.includes("rw ["+map+" (i+4) (by omega)] at ng_"+q)&&d.body.includes("change "+to+" (i+4)+10*(carry "+q+" (i+5)+backCarry "+q+" (N+1) (i+4))"),{q,to,map});
 ok("same-growing-map",d.body.includes("growing_balance m N (i+4) hm (by omega) hRoomAfter hMG")&&d.body.includes("rw [hMK (i+4) hRoomAfter] at gm")&&d.body.includes("have hPred : i+4-1=i+3 := by omega"),"No replacement M or K.");
 ok("M12-matched-five-base",d.body.includes("have hMMatched : m (i+3)=5+9*backCarry m N (i+3)")&&d.body.includes("rcases hMChoice with hFive | hFourteen"),"Both inherited M12 phases remain.");
 ok("small-parent-extraction",d.body.includes("hOld.1.2 hNine hLower hUpper")&&d.body.includes("hMChoice,hMLowBack")&&d.body.includes("hLK,hLJ,hLC,hLB,hKB,hJB"),"The complete old32 small profile is reused from the full33 parent.");
 ok("other-parent-branch-closed-only-under-guard",d.body.includes("have hKEleven := hLarge.1")&&d.body.includes("intro hNine hTwelve hFourteenNext hFifteenNext hKTen"),"No change to the caller domain.");
 for(const[t,evidence]of [
 ["have hCBack : backCarry c (N+1) (i+4)=0","F12fourteen"],
 ["have hBBack : backCarry b (N+1) (i+4)=1","F12fourteen"],
 ["have hBNotNine : b (i+4)≠9","B13nine would F13nine"],
 ["b (i+4)=11 ∨ b (i+4)=12 ∨ b (i+4)=15 ∨ b (i+4)=16","fourteen four cases"],
 ["have hCBack : backCarry c (N+1) (i+4)=1","F12fifteen"],
 ["have hBBack : backCarry b (N+1) (i+4)=0","F12fifteen"],
 ["b (i+4)=1 ∨ b (i+4)=5 ∨ b (i+4)=6","fifteen three cases"],
 ["have hKRange : 5≤k (i+4) ∧ k (i+4)≤7","shared M output bound"],
 ["have hMNine :","correlated M13nine implication"]])ok("analytic-"+evidence,d.body.includes(t),t);
 ok("seven-explicit-row-proofs",(d.body.match(/have hValues :/g)||[]).length===7,"Seven analytic cases, no native_decide.");
 ok("row-type-continuations",!d.body.split("\n").some((l,n,ls)=>l.includes("have hValues :")&&ls[n+1]&&!/^ {14}\S/.test(ls[n+1])),"All row proof continuations align inside their local type.");
 ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"Ordinary Lean tactics only.");
 ok("no-mixed-ray",!O.source.raw.includes("GrowingMatchedNineFiniteRay")&&!d.body.includes("ray_impossible"),"No finite ray claim in either reflected phase.");
 ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
 ok("single-import-parent",O.source.raw.startsWith("import "+B.parent.module+"\n"),B.parent.module);
 ok("source-audit-axioms",(O.source.raw.match(/#print axioms/g)||[]).length===1&&(O.audit.raw.match(/#print axioms/g)||[]).length===1,B.endpoint);
 const meta=JSON.parse(O.metadata.raw);ok("metadata-full-type",meta.endpoints.length===1&&meta.endpoints[0].arity===33&&meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result,meta.endpoints[0]);
 const R=JSON.parse(B.data.report.raw),rows=R.rows,counts=Object.fromEntries(B.families.map(r=>[r.id,0]));
 ok("saved-new-data-counts",R.assignments===4864&&R.compatible===324&&R.retained===74&&rows.length===74,{assignments:R.assignments,compatible:R.compatible,retained:R.retained});
 ok("data-is-supplementary",R.native===0&&B.data.two_reports_exact===true,R.claim);
 const family=r=>B.families.filter(z=>z.f12===r.f_previous&&["k","j","c","b"].every(q=>z[q]===r.coefficients[q])&&z.backs.every((x,n)=>x===null||x===r.after_back[["k","j","c","b"][n]])&&(z.fValue===undefined?r.coefficients.f===z.fOffset+r.after_back.b:r.coefficients.f===z.fValue));
 for(let n=0;n<rows.length;n++){
  const r=rows[n],v=r.coefficients,l=r.low,b=r.back,ln=r.after_low,bn=r.after_back;
  const values={m:r.m_next,...v};
  ok("actual-carry-inequalities-"+n,["m","k","j","c","b"].every(q=>[l[q],b[q],ln[q],bn[q]].every(x=>x===0||x===1)&&values[q]>=0&&values[q]<=18&&10*ln[q]<=values[q]+l[q]&&values[q]+l[q]<=10*ln[q]+9&&10*b[q]<=values[q]+bn[q]&&values[q]+bn[q]<=10*b[q]+9),{row:n});
  ok("actual-growing-balance-"+n,v.k+10*(ln.m+(r.m_previous===5?0:1))===r.m_next+r.m_previous+l.m+b.m,{row:n});
  ok("four-ng-balances-"+n,v.j+10*(ln.k+b.k)===2*v.k+l.k+bn.k&&v.c+10*(ln.j+b.j)===2*v.j+l.j+bn.j&&v.b+10*(ln.c+b.c)===2*v.c+l.c+bn.c&&v.f+10*(ln.b+b.b)===2*v.b+l.b+bn.b,{row:n});
  ok("retained-incoming-frame-"+n,[5,14].includes(r.m_previous)&&l.m===(r.m_previous===5?0:1)&&l.k===1&&l.j===0&&l.c===0&&l.b===0&&b.k===0&&b.j===1&&b.c===r.delta&&b.b===1-r.delta&&r.f_previous===14+r.delta,{row:n});
  ok("complete-common-M-result-"+n,ln.m===b.m&&r.m_next+5===v.k+9*b.m&&(r.m_next!==9||(r.m_previous===14&&bn.m===1)),{row:n,m_previous:r.m_previous,m_next:r.m_next});
  const f=family(r);ok("unique-complete-family-"+n,f.length===1,{row:n,family:f.map(x=>x.id)});counts[f[0].id]++;
  ok("shared-outgoing-low-"+n,ln.k===0&&ln.j===1&&ln.c===r.delta&&ln.b===1-r.delta,{row:n});
 }
 ok("all-seven-families-nonempty",Object.values(counts).every(x=>x>0),counts);
 ok("exact-family-counts",JSON.stringify(counts)===JSON.stringify(R.family_counts),counts);
 ok("both-M12-phases",JSON.stringify([...new Set(rows.map(r=>r.m_previous))].sort((a,b)=>a-b))==="[5,14]",[...new Set(rows.map(r=>r.m_previous))]);
 ok("all-M13-wraps",JSON.stringify([...new Set(rows.map(r=>r.m_next))].sort((a,b)=>a-b))==="[0,1,2,9,10,11]",[...new Set(rows.map(r=>r.m_next))]);
 ok("both-F12-arms",rows.some(r=>r.f_previous===14)&&rows.some(r=>r.f_previous===15),[14,15]);
 ok("no-data-producer-replay",!I.replay_data_producer,"This checker validates the stored new adjacent states directly; it does not execute an old or current census.");
 for(const text of [
 "Author source/API review, not independent peer or native acceptance.",
 "The entire parent full33 domain and conclusion are retained exactly.",
 "The new five guards stay conclusion-side; no actual caller is strengthened.",
 "Only the remaining K11ten branch is refined; the parent K11eleven result remains available.",
 "F12fourteen has four correlated successor families; F12fifteen has three.",
 "Both M12five/fourteen phases survive, including the M13zero/nine wrap.",
 "The complete shared M relation fixes lowM14 and keeps the conditional M13nine correlation.",
 "Outgoing K/J/C/B low and reflected bits are part of each result, rather than independently recombined.",
 "Four literal private helpers are reused without new proof credit.",
 "Each physical column is tied to the SAME maps and widths through exact Foundation balances.",
 "Index aliases are explicitly normalized before arithmetic tactics.",
 "Supplementary DATA was saved with code/input before its original two executions; this report checks stored records without redoing the producer.",
 "The 74 local states are necessary adjacent-carry states, not finite symmetric histories or actual196 occurrences.",
 "No finite growing ray is applied to a mixed M/K reflected phase.",
 "No source correction, native failure, host execution, provider acquisition or ref action is claimed.",
 "The later actual24 attachment must preserve SAME rows/cut and derive every conclusion-side guard from existing canonical suppliers."
 ])findings.push({text});
 return{schema:"p196-high17-nine-thirteenth-small-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,data_report:B.data.report.pin,native:0};
}