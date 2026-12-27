return function checkNGFourteen(I){
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {compact,declaration,firstConj};")(),checks=[],findings=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);function ok(label,c,e){checks.push({label,pass:!!c,...(e===undefined?{}:{evidence:e})});if(!c)throw Error("FAIL "+label);}const note=s=>findings.push(s);
 function pin(k,s,p){const a=H.textPin(s);ok(k,["bytes","sha256","git_blob"].every(x=>a[x]===p[x]),a);}
 function table(s,n){let a=s.indexOf("def "+n+" ");a=s.indexOf(":=",a)+2;while(/\s/.test(s[a]))a++;let d=0,b=a;do{if(s[b]==="[")d++;if(s[b]==="]")d--;b++;}while(d);return JSON.parse(s.slice(a,b).replace(/\(/g,"[").replace(/\)/g,"]"));}
 function carry(q,k){let c=0;for(let i=0;i<k;i++)c=Math.floor((q[i]+c)/10);return c;}
 const f=(q,c)=>(q+c)%10+(q+Math.floor((q+c)/10))%10;
 pin("whole source",I.source,I.source_pin);pin("whole audit",I.audit,I.audit_pin);for(const[k,s]of Object.entries(I.contexts))pin("context "+k,s,I.pins[k]);
 const B=new Function(I.builder+";return buildNGFourteen;")()(P,I.build_inputs);
 ok("complete source/audit reproduction",B.source===I.source&&B.audit===I.audit);
 const A=P.declaration(I.source,"theorem "+B.name),AA=P.declaration(I.audit,"example"),par=P.declaration(I.contexts.parent_source,"theorem actual196_older_third_four_nongrowing_history"),pa=P.declaration(I.contexts.parent_audit,"example"),ac=P.firstConj(A.result),aac=P.firstConj(AA.result);
 ok("full24 original public domain",A.args.length===24&&eq(A.groups,par.groups)&&eq(AA.groups,pa.groups));
 ok("whole source parent",ac.first===par.result);ok("whole expanded parent",aac.first===pa.result);
 const needle="N=T+1∧L=T+5",add="∧(L=18→columnSummN6≠3∧columnSummN6≠12)",pt=P.compact(P.firstConj(par.result).tail),pat=P.compact(P.firstConj(pa.result).tail);
 ok("one SAME-X source extension",pt.split(needle).length===2&&P.compact(ac.tail)===pt.replace(needle,needle+add));
 ok("one SAME-X audit extension",pat.split(needle).length===2&&P.compact(aac.tail)===pat.replace(needle,needle+add));
 note("The original24 domain and complete source/audit parent are retained. Only the existing SAME-X record gains L18 implies M6 neither3 nor12.");
 const p=table(I.contexts.w_source,"fiveQuadruples"),ng=p.filter(x=>x[0][1]===11);ok("all four NG groups",p.length===5&&ng.length===4);
 const profiles=[];
 for(const[i,[M,S,V,W]]of ng.entries()){
  const cS=carry(S,6),profile={M,S,V,W,W5:carry(W,5),W6:carry(W,6),V5:carry(V,5),V6:carry(V,6),S6:cS};
  ok("finite profile "+i,profile.W5===0&&profile.W6===1&&profile.V5===1&&profile.V6===0&&V[5]<=8&&S[5]===2*V[5]+1&&(cS!==0||V[5]+19===2*W[5]),profile);
  const cv=[0,1].filter(c=>(V[5]+1)%10+(V[5]+c)%10===S[5]);ok("V carry8 forced "+i,eq(cv,[0]),cv);
  if(cS===0){const cw=[0,1].filter(c=>W[5]%10+(W[5]+c)%10===V[5]);ok("W carry8 forced "+i,eq(cw,[1]),cw);}
  profiles.push(profile);
 }
 note("All four exact profiles force carryV8=0; S carry6=0 also forces carryW8=1.");
 const vRows=[];for(let v=0;v<=18;v++){const c7=Math.floor(v/10),c8=Math.floor((v+c7)/10);if(c8!==0)continue;const s=f(v,0);ok("V center "+v,v<=9&&s===2*v);vRows.push({v,c7,c8,s});}
 ok("complete V center range",vRows.length===10);
 note("Actual width14 symmetry and V carry6=carry8=0 give V6<=9 and S6=2V6.");
 const wRows=[];for(let w=0;w<=18;w++){const c7=Math.floor((w+1)/10),c8=Math.floor((w+c7)/10);if(c8!==1)continue;const v=f(w,1);ok("W center "+w,c7===1&&v===2*((w+1)%10));wRows.push({w,c7,c8,v});}
 ok("complete W center range",wRows.length===10);
 note("If S carry6=0, W carry6=carry8=1 forces carry7=1, V6 even, and S6 divisible4.");
 const outcomes=[];
 for(const r of vRows){const m=f(r.s,1);ok("S carry1 target exclusion "+r.v,m!==3&&m!==12);outcomes.push({branch:"S_carry6_1",v:r.v,s:r.s,m});}
 for(const r of wRows.filter(r=>r.v<=9)){const s=2*r.v,m=f(s,0);ok("S carry0 target exclusion "+r.w,m!==3&&m!==12);outcomes.push({branch:"S_carry6_0",w:r.w,v:r.v,s,m});}
 ok("all15 center outcomes",outcomes.length===15);
 note("The15 complete scalar-center outcomes all exclude3 and12; full folded-word diagnostic data are not a proof dependency.");
 const hs=P.compact(I.build_inputs.helpers),ap=P.compact(I.build_inputs.proof);
 for(const name of["folded_emission_no_overflow","carry_bounded"])ok("Foundation API "+name,I.contexts.foundation.includes("theorem "+name));
 for(const token of["changev6=v7athV67","changew6=w7athW67","carryv8=(v7+carryv7)/10","carryw8=(w7+carryw7)/10","s6=2*v6","v6=2*((w6+1)%10)"])ok("center equation "+token,hs.includes(token));
 for(const token of["havehN14:N=14:=byomega","havehP14:P=14","havehR14:R=14","havehQ14:Q=14","havehNR:=hNG.2.2.2","rw[hP14]athSRecordhVRecordhWRecordhSZerohsAdm","rw[hR14]athVRecordhWRecordhVZerohvAdm","rw[hQ14]athWRecordhwAdm"])ok("SAME width binding "+token,ap.includes(token));
 note("P/R/Q normalization explicitly includes the correlated W record; original clocks and maps are retained.");
 ok("same24 supplier call",ap.includes("actual196_older_third_four_nongrowing_history"+P.compact(par.args.join(" "))));
 ok("whole parent constructor",ap.includes("refine⟨hCurrent,?_⟩"));
 ok("same X record constructor",ap.includes("refine⟨x,T,hx,hT12,hXW,hPred,hSix,hFive,hPairs,hXGrow,hQT,hClocks,hNT,hLT,?_⟩"));
 ok("SAME normalized columns",ap.includes("(columnSumw14)(columnSumv14)(columnSums14)(columnSummN)")&&ap.includes("hWRecord.2.2.2.2hM11"));
 note("All four NG groups are covered without consuming the separate group2 exclusion.");
 ok("both F5 alternatives",A.result.includes("columnSum f U 5 = 6")&&A.result.includes("columnSum f U 5 = 15"));
 ok("free M back6",!/\bbackCarry\s+\(columnSum m N\)\s+N\s+6\s*=\s*[01]/.test(A.result));
 ok("no unchecked proof token",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ok("literal axiom audit",I.audit.includes("#print axioms "+B.module+"."+B.name)&&I.audit.includes("#check @"+B.module+"."+B.name));
 note("Both F5 cases and unassigned M-back6 remain; there is no extra public premise.");
 note("NG875+17 and W1048+19 reviews are reused without rerunning rank certificates.");
 note("The source-only width-rewrite correction is preserved in history; no native failure was observed.");
 note("This local statement alone does not exclude width18. A complementary forward necessity is still a separate task.");
 note("SOURCE_ONLY_UNCOMPILED: native compile, replay and literal audit admission remain pending; P196 UNDECIDED.");
 return{schema:"p196-ng-width14-center-author-report-v1",status:"PASS_AUTHOR_SOURCE_API_DATA_NATIVE_PENDING",passed:checks.length,findings,checks,source:I.source_pin,audit:I.audit_pin,full24:A,expanded_audit:AA,profiles,V_center_rows:vRows,W_center_rows:wRows,complete_center_outcomes:outcomes,reused:I.reused,history:I.history,qualification:{native:0,host:0,provider_original:0,accepted:false,fixed15_unchanged:true,P196:"UNDECIDED"}};
};