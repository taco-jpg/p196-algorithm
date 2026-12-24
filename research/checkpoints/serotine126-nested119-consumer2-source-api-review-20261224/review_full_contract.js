function reviewNested119Contracts(inputs){
 const {source,audit,isolation,matrix,correlations,firsthit,strongentry}=inputs;
 const checks=[];const compact=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
 const tokens=s=>(s.match(/[A-Za-z_][A-Za-z_0-9'.]*|\d+|∀|∧|∨|→|¬|≤|≥|≠|:=|[()[\]{}:,=+*/<>-]/g)||[]).join(" ");
 function check(name,passed,details){checks.push({name,passed:!!passed,...(details===undefined?{}:{details})});}
 function header(text,name){
  const marker="theorem "+name;const at=text.indexOf(marker);if(at<0)throw Error("missing theorem "+name);
  const end=text.indexOf(":= by",at);if(end<0)throw Error("missing body "+name);let raw=text.slice(at+marker.length,end).trim(),groups=[];
  while(raw.startsWith("(")){let depth=0,end=-1;for(let i=0;i<raw.length;i++){if(raw[i]==="(")depth++;if(raw[i]===")"&&--depth===0){end=i;break;}}
   if(end<0)throw Error("binder balance");const g=raw.slice(1,end),colon=g.indexOf(":");if(colon<0)throw Error("untyped binder");groups.push({names:g.slice(0,colon).trim().split(/\s+/),type:g.slice(colon+1).trim()});raw=raw.slice(end+1).trim();}
  if(!raw.startsWith(":"))throw Error("return colon");return{groups,result:raw.slice(1).trim()};
 }
 function defBody(text,name){const marker="def "+name;const at=text.indexOf(marker);if(at<0)throw Error("missing def "+name);const eq=text.indexOf(":=",at);let end=text.length;for(const tail of ["\n/--","\n\nprivate theorem","\n\n\nprivate theorem","\n\n"]) {let k=text.indexOf(tail,eq+2);if(k>=0)end=Math.min(end,k);}return text.slice(eq+2,end).trim();}
 const first=header(source,"actual196_prior119_hundred_nested_matrix"),second=header(source,"complete119_first_hit_nested_prior_matrix"),old=header(firsthit,"complete119_first_hit_prior_classification"),iso=header(isolation,"complete119_first_hit_isolated_prior_classification");
 const binderType=gs=>"∀ "+gs.slice(0,2).map(g=>"("+g.names.join(" ")+" : "+g.type+")").join(" ")+",\n"+gs.slice(2).map(g=>"("+g.type+")").join(" →\n")+" →\n";
 function ordinaryBinderType(gs){return "∀ "+gs.slice(0,2).map(g=>"("+g.names.join(" ")+" : "+g.type+")").join(" ")+",\n"+gs.slice(2).map(g=>(g.type.startsWith("∀")?"("+g.type+")":g.type)).join(" →\n")+" →\n";}
 const newBody=defBody(source,"Earlier119NestedMatrix"),matrixBody=defBody(matrix,"Head117ClockMatrix"),isoBody=defBody(isolation,"Earlier119IsolatedClock"),sharpBody=defBody(correlations,"Earlier119SharpenedSecondClock"),casesBody=defBody(correlations,"CanonicalSharpenedClockCases");
 const rowMap={s:{name:"s",width:"D"},u:{name:"v",width:"E"},r:{name:"r",width:"F"},q:{name:"u",width:"A"}},widthMap={A:"D",B:"E",C:"F",W:"A"};let replacements=[];
 let expandedMatrix=matrixBody.replace(/\bcarry\s+(s|u|r|q)\s+(A|B|C|W)\b/g,(_,row,width)=>{const r=rowMap[row];const id="__CALL"+replacements.length+"__";replacements.push("carry (columnSum "+r.name+" "+r.width+") "+widthMap[width]);return id;});
 expandedMatrix=expandedMatrix.replace(/\b(s|u|r|q)\s+([01])\b/g,(_,row,col)=>{const r=rowMap[row];const id="__CALL"+replacements.length+"__";replacements.push("columnSum "+r.name+" "+r.width+" "+col);return id;});
 check("matrix substitution handles every row occurrence",!/\b(s|u|r|q)\b/.test(expandedMatrix));
 expandedMatrix=expandedMatrix.replace(/\b(A|B|C|W)\b/g,x=>widthMap[x]).replace(/__CALL(\d+)__/g,(_,i)=>replacements[Number(i)]);
 const expectedCall="Head117ClockMatrix (columnSum s D) (columnSum v E) (columnSum r F) (columnSum u A) D E F A";
 const callPosition=newBody.indexOf("Head117ClockMatrix");
 check("exact matrix application row/width order",tokens(newBody.slice(callPosition))===tokens(expectedCall));
 const expandedNested=newBody.slice(0,callPosition)+expandedMatrix;
 function expandReturn(r){return r.replace("Earlier119NestedMatrix t W g",expandedNested);}
 const expected1=ordinaryBinderType(first.groups)+expandReturn(first.result);
 const expected2=ordinaryBinderType(second.groups)+expandReturn(second.result);
 const examples=[...audit.matchAll(/\bexample\s*:([\s\S]*?)\s*:=\s*\n\s*(actual196_prior119_hundred_nested_matrix|complete119_first_hit_nested_prior_matrix)/g)].map(m=>({type:m[1].trim(),theorem:m[2]}));
 check("two full imported examples",examples.length===2);
 check("full raw endpoint expanded audit type",examples.length===2&&tokens(examples[0].type)===tokens(expected1),{expected:expected1,observed:examples[0]?.type});
 check("full first-hit endpoint expanded audit type",examples.length===2&&tokens(examples[1].type)===tokens(expected2),{expected:expected2,observed:examples[1]?.type});
 check("source direct import scope exact",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterElevenNineHundredIsolation","P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix"]));
 check("exact two public endpoints",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(["actual196_prior119_hundred_nested_matrix","complete119_first_hit_nested_prior_matrix"]));
 const endpoints=["actual196_prior119_hundred_nested_matrix","complete119_first_hit_nested_prior_matrix"];
 for(const [label,s]of [["source",source],["audit",audit]])check(label+" two exact axiom queries",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(endpoints));
 check("no proof escapes or extra declarations",!/\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b/.test(source+"\n"+audit));
 check("finite unchanged source heartbeat limit",source.includes("set_option maxHeartbeats 4000000")&&!source.includes("set_option maxHeartbeats 0"));
 check("four raw hypotheses without added row/carry premises",first.groups.length===6&&JSON.stringify(first.groups.slice(2).map(g=>g.names.join(" ")))===JSON.stringify(["ht","hg","h0","h1"]));
 check("t bound and original incoming g head retained",tokens(first.groups[2].type)==="9 ≤ t"&&tokens(first.groups[3].type)===tokens("Canonical (orbit 196 (t-3)) g W")&&tokens(first.groups[4].type)===tokens("columnSum g W 0 = 11")&&tokens(first.groups[5].type)===tokens("columnSum g W 1 = 9"));
 check("complete isolation object is first new conjunct",compact(newBody).startsWith("Earlier119IsolatedClocktWg∧")&&source.includes("refine ⟨hfull, ?_⟩"));
 check("isolation first projection is full sharpened record",compact(isoBody).startsWith("Earlier119SharpenedSecondClocktWg∧"));
 check("sharpened second projection is quantified SAME rows",compact(sharpBody).startsWith("Earlier119ClocktWg∧∀(u:Nat→Nat)(A:Nat),Canonical(orbit196(t-6))uA→")&&compact(sharpBody).includes("∀(v:Nat→Nat)(B:Nat),Canonical(orbit196(t-5))vB→∀(r:Nat→Nat)(C:Nat),Canonical(orbit196(t-4))rC→"));
 check("exact hfull.1.2 call supplies given u and actual auxiliaries",source.includes("hfull.1.2 u A hu x B hx y C hy"));
 check("auxiliary canonical_exists uses actual t-5 and t-4",source.includes("canonical_exists (orbit 196 (t-5))")&&source.includes("canonical_exists (orbit 196 (t-4))")&&(source.match(/obtain ⟨[xy], [BC], h[xy]⟩/g)||[]).length===2);
 const arms=casesBody.split(/\)\s*∨\s*\(/);check("sharpened source exactly three arms",arms.length===3);
 check("000 and010 arms both force initial carry0",arms.length===3&&arms.slice(0,2).every(s=>compact(s).includes("carry(columnSumuA)A=0")));
 check("100 arm gives current outer11 and exact second7",arms.length===3&&compact(arms[2]).includes("carry(columnSumuA)A=1")&&compact(arms[2]).includes("columnSumuA0=11")&&compact(arms[2]).includes("(columnSumuA1=7∧columnSumvB1=9∧columnSumrC1=9)"));
 check("head117 consumed only in100 proof branch",source.includes("rcases hcases with hc | hc | hc\n  · have hzero := hc.1\n    omega\n  · have hzero := hc.1\n    omega\n  · rcases hc with ⟨cu1, cx, cy, hu0, hx0, hy0, hB, hC, hWidth, htrip⟩")&&source.includes("hu hu0 htrip.1 s D hs' v E hv' r F hr'"));
 for(const [row,width,sub,name]of [["s","D",3,"hs"],["v","E",2,"hv"],["r","F",1,"hr"]]){
  const original=6+sub;
  check("same "+row+" row at t-"+original,compact(newBody).includes("Canonical(orbit196(t-"+original+"))"+row+width+"→"));
  check("explicit natural subtraction transport "+row,source.includes("show (t-6)-"+sub+" = t-"+original+" by omega")&&source.includes("exact "+name));
 }
 check("given u at t-6 and growth guard preserved",compact(newBody).includes("Canonical(orbit196(t-6))uA→carry(columnSumuA)A=1→"));
 check("matrix current-row call exact time and width",source.includes("actual196_head117_prior_clock_matrix\n      (t-6) u A (by omega) hu hu0 htrip.1 s D hs' v E hv' r F hr'"));
 check("new first-hit wrapper has exactly12 original premises",second.groups.length===14&&old.groups.length===14&&iso.groups.length===14);
 const premiseNames=["hold","ht","hcan","hfirst","hpal","hz","hlow","hk","hk4","hg","hov","hlater"];
 for(let i=0;i<12;i++){check("unchanged first-hit premise "+premiseNames[i],second.groups[i+2].names[0]===premiseNames[i]&&tokens(second.groups[i+2].type)===tokens(old.groups[i+2].type)&&tokens(second.groups[i+2].type)===tokens(iso.groups[i+2].type));}
 check("unchanged selected parameter tuple",tokens(second.groups.slice(0,2).map(g=>g.names.join(" ")+":"+g.type).join(","))===tokens(old.groups.slice(0,2).map(g=>g.names.join(" ")+":"+g.type).join(",")));
 check("old full record call preserves all arguments",source.includes("t L k W d e g hold ht hcan hfirst hpal hz hlow hk hk4 hg hov hlater"));
 check("complete first-hit record retained as first conjunct",compact(second.result).startsWith("Complete119FirstHittLkWdeg∧")&&source.includes("refine ⟨hfull.1, ?_⟩"));
 check("new conditional uses incoming g and k=3",compact(second.result).includes("(k=3→columnSumgW0=11→columnSumgW1=9→Earlier119NestedMatrixtWg)")&&!/columnSum\s+e\b/.test(second.result));
 check("k substitution and late lower-bound transport explicit",source.includes("intro hk3 h0 h1\n  subst k\n  exact actual196_prior119_hundred_nested_matrix t W g (by omega) hg h0 h1"));
 const struct=firsthit.slice(firsthit.indexOf("structure Complete119FirstHit"),firsthit.indexOf("/-- The same original selected tuple"));
 const fields=[...struct.matchAll(/^  (\w+) :/gm)].map(m=>m[1]);const expectedFields=["original","late","canonical_final","no_earlier_palindrome","final_palindrome","final_carry","final_low","k_positive","k_bounded","incoming","incoming_carry","subsequent_carries","prior119"];
 check("complete original record has all13 pinned fields",JSON.stringify(fields)===JSON.stringify(expectedFields));
 check("strong selected record still includes entry and k4 fields",strongentry.includes("entry : EntryFrontier.EntryProfiledRun t L k W d e g")&&strongentry.includes("four : k = 4 → FourEntryStrong.StrongFourFirstHit t L W d e g"));
 const matrixCommon=["3 ≤ D","4 ≤ A","E = D","F = A","carry (columnSum s D) D = 0","carry (columnSum r F) F = 0","columnSum r F 0 = 5","columnSum r F 1 = 13","columnSum u A 0 = 11","columnSum u A 1 = 7"];
 for(const item of matrixCommon)check("expanded matrix common conjunct "+item,examples.length===2&&examples.every(e=>compact(e.type).includes(compact(item))));
 const expectedBranches=[
"carry (columnSum v E) E = 0 ∧ columnSum s D 0 = 1 ∧ columnSum s D 1 = 8 ∧ columnSum v E 0 = 2 ∧ columnSum v E 1 = 16 ∧ A = D",
"carry (columnSum v E) E = 1 ∧ columnSum s D 0 = 7 ∧ columnSum s D 1 = 4 ∧ columnSum v E 0 = 14 ∧ columnSum v E 1 = 8 ∧ A = D + 1",
"carry (columnSum v E) E = 1 ∧ columnSum s D 0 = 7 ∧ columnSum s D 1 = 8 ∧ columnSum v E 0 = 14 ∧ columnSum v E 1 = 17 ∧ A = D + 1"
 ];for(let i=0;i<3;i++)check("full matrix branch "+["000","010a","010b"][i],examples.length===2&&examples.every(e=>compact(e.type).includes(compact(expectedBranches[i]))));
 return{schema:"p196-r126-nested119-contract-review-v1",status:checks.every(c=>c.passed)?"COMPLETE_CONTRACT_SOURCE_REVIEW_PASS_NATIVE_PENDING":"CONTRACT_REVIEW_FAILED",check_count:checks.length,checks,failures:checks.filter(c=>!c.passed),derived_expanded_matrix:expandedMatrix,derived_expanded_predicate:expandedNested,derived_imported_types:[expected1,expected2],first_hit_premises:second.groups.slice(2),source_modified:false,native_commands:0,lean_compilation:"NOT_EXECUTED",actual_axioms:"NOT_OBSERVED"};
}
