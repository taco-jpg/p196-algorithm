function checkWidthEighteen(I){
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {compact,declaration,firstConj,privatePart,between,argumentsOf};")();
 const checks=[],findings=[];
 function ok(label,condition,evidence){checks.push({label,pass:!!condition,...(evidence===undefined?{}:{evidence})});if(!condition)throw Error("FAIL "+label);}
 function pin(label,s,p){const a=H.textPin(s);ok(label,["bytes","sha256","git_blob"].every(k=>a[k]===p[k]),a);}
 function note(s){findings.push(s);}
 function table(s,name){const start=s.indexOf("def "+name+" ");if(start<0)throw Error(name);let i=s.indexOf(":=",start)+2;while(/\s/.test(s[i]))i++;let d=0,j=i;do{if(s[j]==="[")d++;if(s[j]==="]")d--;j++;}while(d);return JSON.parse(s.slice(i,j).replace(/\(/g,"[").replace(/\)/g,"]"));}
 function carry(q,k){let c=0;for(let i=0;i<k;i++)c=Math.floor(((q[i]||0)+c)/10);return c;}
 function step(q){let c=0;const e=q.map(x=>{const z=x+c;c=Math.floor(z/10);return z%10;});if(c)e.push(c);return {word:e.map((x,i)=>x+e[e.length-1-i]),clock:c};}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 for(const[k,s]of Object.entries(I.contexts))pin("genuine context "+k,s,I.pins[k]);
 pin("complete source",I.source,I.source_pin);pin("complete audit",I.audit,I.audit_pin);pin("complete retained-data handoff",I.handoff_raw,I.handoff_pin);
 const B=new Function(I.builder+";return buildWidthEighteen;")()(P,I.build_inputs);
 ok("builder recreates exact source and full2 audit",B.source===I.source&&B.audit===I.audit);
 note("Both generated outputs are exactly reconstructed from the complete source inputs.");
 const A=P.declaration(I.source,"theorem actual196_current_six_width_eighteen"),D=P.declaration(I.source,"theorem actual196_current_six_width_eighteen_direct");
 const PA=P.declaration(I.contexts.parent_source,"theorem actual196_older_third_four_nongrowing_history"),EA=P.declaration(I.contexts.parent_audit,"example");
 const ac=P.firstConj(A.result),auditAt=[...I.audit.matchAll(/\bexample\b/g)].map(m=>m.index);
 ok("two literal imported examples",auditAt.length===2);
 const AA=P.declaration(I.audit.slice(auditAt[0]),"example"),DA=P.declaration(I.audit.slice(auditAt[1]),"example"),aac=P.firstConj(AA.result);
 ok("actual24 complete public domain exact",A.args.length===24&&eq(A.groups,PA.groups)&&eq(AA.groups,PA.groups));
 ok("entire unexpanded parent retained",ac.first===PA.result);
 ok("entire expanded parent retained",aac.first===EA.result);
 ok("new implication has only existing r6 D5 guards",P.compact(ac.tail)==="∧(r=6→columnSumdL5=14→18≤L)"&&P.compact(aac.tail)===P.compact(ac.tail));
 ok("direct6 domain exactly current-six",D.args.length===6&&eq(D.args,["t","d","L","hd","hL","hCurrent"])&&P.compact(D.groups.join(""))==="(t:Nat)(d:Nat→Nat)(L:Nat)(hd:Canonical(orbit196t)dL)(hL:6≤L)(hCurrent:wordPrefix(columnSumdL)6=[1,7,15,11,6,14])");
 ok("direct6 whole literal audit",eq(D.groups,DA.groups)&&D.result===DA.result&&D.result===B.direct_result);
 note("The full24 theorem retains the whole current NG parent; the independent full6 theorem constructs all five predecessor representations internally.");
 for(const name of[B.actual_name,B.direct_name]){
  ok("literal print/axiom audit "+name,I.audit.includes("#check @P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen."+name)&&I.audit.includes("#print axioms P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen."+name)&&I.source.includes("#print axioms "+name));
 }
 const vec=PA.args.join(" "),body=P.compact(I.build_inputs.actual_proof);
 for(const name of["ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history","ActualElevenCurrentSixThirdOnly.actual196_current_six_third_only","ActualElevenOlderThirdGrowingEarlierChain.actual196_older_third_growing_earlier_chain"])
  ok("same24 invocation "+name,body.includes(P.compact(name+vec)));
 ok("whole parent exact first conjunct proof",I.build_inputs.actual_proof.includes("refine ⟨hCurrent, ?_⟩"));
 ok("same actual M aligned between suppliers",body.includes("canonical_columns_agree(orbit196(t-8))mmgNNghmhmg")&&body.includes("(hMCols1(byomega)).symm.transhM2"));
 ok("width17 derives NG widths and width12",body.includes("havehN13eq:N=13:=byomega")&&body.includes("P=13∧R=13∧Q=13")&&body.includes("havehT12eq:T=12:=byomega"));
 ok("growing width10 exact symmetry",body.includes("havehU10:U0=10:=byomega")&&body.includes("columnSum_symmetricugU04(byomega)")&&body.includes("simpaonly[hU10]usinghSym"));
 note("The growing and nongrowing branches use canonical agreement for the same orbit time, not an independently selected prefix.");
 const triples=table(I.contexts.w_source,"fiveQuadruples"),pairs=table(I.contexts.parent_source,"remainingPairs"),u=table(I.contexts.growing_source,"twelvePrefixes"),handoff=JSON.parse(I.handoff_raw);
 ok("five quadruples complete shape",triples.length===5&&triples.every(q=>q.length===4&&q.every(w=>w.length===6)));
 const expected=handoff.output.rows.flatMap(q=>q.remaining_after_both.map(x=>[q.W,x]));
 ok("all28 correlated W/X pairs literal match",pairs.length===28&&eq(pairs,expected));
 ok("retained distinct X count25",new Set(pairs.map(p=>JSON.stringify(p[1]))).size===25);
 ok("exhaustive branch split",triples.every(q=>q[0][1]===2||q[0][1]===11));
 const profileRows=triples.filter(q=>q[0][1]===11).map(([M,S,V,W])=>({M,S,V,W,Vcarry5:carry(V,5),V5:V[5],S5:S[5]}));
 for(const [i,r]of profileRows.entries())ok("NG profile "+i,r.Vcarry5===1&&r.V5<=8&&r.S5===2*r.V5+1,r);
 ok("all four NG profiles represented",profileRows.length===4);
 note("All four actual NG profiles have carryV5=1, V5<=8, and odd S5=2*V5+1.");
 const centerRows=[];
 for(const[i,[W,X]]of pairs.entries()){
  const r=profileRows.find(p=>eq(p.W,W));if(!r)throw Error("unknown W");
  const cX=carry(X,6),W6=2*((X[5]+cX)%10),cW=carry(W,6);
  ok("even-center pair "+i,W6>=14&&cW===1,{W,X,Xcarry6:cX,Wcenter:W6,Wcarry6:cW});
  const x=X.concat([...X].reverse()),s1=step(x),s2=step(s1.word),s3=step(s2.word);
  const matches={W:eq(s1.word.slice(0,6),W),V:eq(s2.word.slice(0,6),r.V),S:eq(s3.word.slice(0,6),r.S)};
  ok("complete width12 diagnostic rejects whole chain "+i,!(matches.W&&matches.V&&matches.S),matches);
  centerRows.push({W,X,Xcarry6:cX,Wcenter:W6,Wcarry6:cW,width12_diagnostic:matches});
 }
 note("The literal28-pair center bound is complete; full folded width12 diagnostics are supplementary and are not hypotheses in the proof.");
 const lowerRows=[];for(let w=14;w<=18;w++){const v=2*((w+1)%10);ok("odd center lower "+w,v>=10&&v<=18);lowerRows.push({w,v});}
 for(let v=10;v<=18;v++)for(let c=0;c<=1;c++)ok("carry7 forced "+v+","+c,Math.floor((v+c)/10)===1);
 note("W6 between14 and18 with carryW6=1 forces V6 between10 and18, so bounded carryV6 forces carryV7=1.");
 for(let v5=0;v5<=8;v5++)ok("odd-even emission contradiction "+v5,2*((v5+1)%10)!==2*v5+1);
 note("At V width13, exact nongrowing emission at5 becomes S5=2*(V5+1), contradicting each retained odd S5.");
 ok("all12 growing words",u.length===12&&new Set(u.map(JSON.stringify)).size===12);
 for(const[i,w]of u.entries())ok("width10 symmetry conflict "+i,w.length===6&&w[4]!==w[5],w);
 note("Every one of the12 actual U prefixes conflicts with width10 symmetry at indices4 and5.");
 const helper=P.compact(I.build_inputs.helpers);
 for(const name of["even_center_overflow","odd_center_no_overflow","folded_emission_no_overflow","carry_bounded","columnSum_symmetric"])
  ok("foundation API available "+name,I.contexts.foundation.includes("theorem "+name)||I.contexts.foundation.includes("lemma "+name));
 for(const s of["FoldedDecimal.even_center_overflowx6hXGrow","FoldedDecimal.odd_center_no_overfloww6hWZero","FoldedDecimal.folded_emission_no_overflowv135","carry_boundedv13hv.2.2.16","change nextColumns v 13 5 ="])
  ok("center proof API "+s,P.compact(I.build_inputs.helpers).includes(P.compact(s)));
 note("The center proof reuses accepted Foundation APIs; fixed Nat indices are explicitly normalized before arithmetic.");
 const proofDecl=P.declaration(I.build_inputs.helpers,"private theorem nongrowing_center_impossible");
 ok("private lemma keeps admissibility and every clock/map",proofDecl.args.length===17&&P.compact(proofDecl.result)==="False"&&["(hx : Admissible 12 x)","(hw : Admissible 13 w)","(hv : Admissible 13 v)","(hXGrow : carry x 12 = 1)","(hWZero : carry w 13 = 0)","(hVZero : carry v 13 = 0)"].every(s=>I.build_inputs.helpers.includes(s)));
 note("No public center, carry, width17, or previous-word assumption was added.");
 ok("no scalar41 bridge used",!I.source.includes("10692504333942970")&&!I.source.includes("thirdWidth17Boundary")&&!I.source.includes("40f26c2c"));
 ok("both inherited F5 alternatives",I.source.includes("columnSum f U 5 = 6")&&I.source.includes("columnSum f U 5 = 15"));
 ok("M reflected carry6 not fixed",!/\bcarry\s+\(columnSum m N\)\s+\(N-6\)\s*=\s*[01]/.test(A.result));
 note("Both inherited F5 alternatives and the unassigned reflected M carry at6 remain.");
 ok("no admitted proof token",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ok("source-only label",I.source.includes("SOURCE_ONLY_UNCOMPILED"));
 note("This is a complete source/API/DATA check, not Lean compilation or theorem admission.");
 ok("reused source reviews not reexecuted",I.reused.length===4&&I.reused.every(x=>x.reexecuted===false));
 note("Existing NG875, growing1652, third-only168 and W1048 reviews are reused without rerunning their certificates.");
 note("All facts concern the current-six conditional branch; P196 remains UNDECIDED.");
 return {schema:"p196-width18-author-review-v1",status:"PASS_AUTHOR_SOURCE_API_DATA_NATIVE_PENDING",passed:checks.length,findings,checks,source:I.source_pin,audit:I.audit_pin,public_contracts:{actual:A,direct:D,expanded_actual:AA,direct_audit:DA},center_rows:centerRows,ng_profiles:profileRows,odd_center_rows:lowerRows,growing_words:u,reused:I.reused,qualification:{native:0,host:0,provider_original:0,accepted:false,fixed15_unchanged:true}};
}