export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const exact=(s,p)=>{const q=pin(s);return q.blob===(p.git_blob??p.blob??p.sha)&&
    (p.bytes===undefined||q.bytes===p.bytes)&&(p.sha256===undefined||q.sha256===p.sha256);};
  const strip=s=>{let out="",depth=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quote){out+=" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      if(c==='"'){quote=true;out+=" ";continue;}out+=c;
    }return out;};
  const balanced=s=>{const stack=[],closes={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(c in closes){if(stack.pop()!==closes[c])return false;}}
    return stack.length===0;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const m=new RegExp("^(?:private\\s+)?(?:def|theorem|lemma)\\s+"+name+"\\b","m").exec(s);
    if(!m)return null;const begin=m.index,end=s.indexOf(":=",begin);return end<0?null:s.slice(begin,end).trim();};
  const defBody=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)return null;
    const b=s.indexOf(":=",m.index)+2,rest=s.slice(b),end=rest.search(/\n\n(?:theorem|end)\b/);
    return rest.slice(0,end<0?rest.length:end).replace(/^\n/,"").trimEnd();};

 const S=I.source.body,A=I.audit.body,P=JSON.parse(I.plan.body),E=JSON.parse(I.original_equation_record.body);
 const M="P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn",NS="Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn";
 const th="actual_four_fourteen_fourteen_fifteen_eleven_late_history",df="FourFourteenFourteenFifteenElevenLateEarlierAt";
 add("fixed whole new source",exact(S,I.source.pin)&&pin(S).blob==="6198f7a31c566e631eb5e7cf1077187e21d07155");
 add("fixed full theorem and whole-predicate audit",exact(A,I.audit.pin)&&pin(A).blob==="8cf0d92bbff5772baab2c738f051aaa0c1f7e6a7");
 add("fixed complete selected plan",exact(I.plan.body,I.plan.pin)&&pin(I.plan.body).blob==="854dcfc27870b85e1b6a502f99f7e4f8948897d8");
 add("fixed retained author equation record",exact(I.original_equation_record.body,I.original_equation_record.pin)&&pin(I.original_equation_record.body).blob==="ec79bf381077c2df17a94b943067272f867c01be");
 const SS=strip(S),AA=strip(A);
 add("source and audit balanced delimiters",balanced(S)&&balanced(A));
 add("no holes, unsafe code or unapproved axiom command",!/\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b/.test(SS+"\n"+AA));
 add("only one public theorem and one predicate",eq([...SS.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[th])&&eq([...SS.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),[df]));
 add("exact four new private helper declarations",eq([...SS.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["first_nongrowing_ports","middle_growing_ports","middle_width_ten","last_nongrowing_cases"]));
 add("explicit strict source elaboration options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 add("absolute public supplier references",S.includes("_root_.Direct196Overflow.BFwdW3LateEightExclusions.actual_late_eight_prefixes_excluded")&&S.includes("_root_.Direct196Overflow.BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible")&&S.includes("_root_.Direct196Overflow.BNeutralNineOneZero.neutral_nine_one_zero_source_cases"));
 const expectedHeader="theorem "+th+" (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : "+df+" t L d";
 add("complete public type has only intended width/time/canonical/head premises",norm(decl(S,th))===norm(expectedHeader));
 const firstExample=AA.slice(AA.indexOf("example"),AA.indexOf(":=",AA.indexOf("example")));
 const normalHeader=norm(decl(S,th).replace("theorem "+th,"example"));
 add("full audit theorem assertion equals complete header",norm(firstExample.replaceAll("_root_."+NS+".",""))===normalHeader);
 const predicate=defBody(S,df),secondStart=AA.indexOf("example",AA.indexOf(":=")+2),bodyStart=AA.indexOf("=\n    (",secondStart)+7,bodyEnd=AA.indexOf(") := rfl",bodyStart),asserted=AA.slice(bodyStart,bodyEnd);
 add("whole expanded predicate audit is literal",bodyStart>=7&&bodyEnd>bodyStart&&norm(predicate)===norm(asserted));
 add("exact audit examples count and rfl body assertion", [...AA.matchAll(/^example\b/gm)].length===2&&AA.includes(") := rfl"));
 add("exact source axiom queries",eq([...SS.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[NS+"."+th,NS+"."+df]));
 add("exact audit axiom queries",eq([...AA.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[NS+"."+th,NS+"."+df]));
 add("full target metadata",P.targets.length===1&&P.targets[0].module===M&&eq(P.targets[0].theorem_endpoints,[NS+"."+th])&&eq(P.targets[0].definition_endpoints,[NS+"."+df])&&P.targets[0].full_theorem_count===1&&P.targets[0].definition_count===1&&exact(S,P.targets[0].source)&&exact(A,P.targets[0].audit));
 add("actual target imports match graph",eq(imports(S),P.targets[0].imports)&&eq(imports(S),P.graph[M]));
 add("audit imports only selected module",eq(imports(A),[M]));
 const B=JSON.parse(I.parent_plans["P196.Direct196Overflow.BFourFourteenFourteenElevenReturn"]);
 add("literal accepted136 basis pin",exact(I.parent_plans["P196.Direct196Overflow.BFourFourteenFourteenElevenReturn"],P.literal_provider_basis));
 add("136 inherited accepted records",Object.keys(P.providers).length===136&&P.accepted_provider_count===136&&Object.keys(B.providers).length===136);
 const names=Object.keys(P.providers);
 for(const m of names){
  add("literal inherited complete record: "+m,eq(P.providers[m],B.providers[m]));
  add("held accepted source identity: "+m,typeof I.provider_sources[m]==="string"&&exact(I.provider_sources[m],P.providers[m].source));
  add("accepted import record: "+m,eq(imports(I.provider_sources[m]),P.providers[m].imports)&&eq(P.graph[m],P.providers[m].imports));
 }
 add("five explicit pending suppliers",Object.keys(P.pending_providers).length===5&&P.pending_provider_count===5&&Object.keys(I.pending_sources).length===5);
 for(const [m,r]of Object.entries(P.pending_providers)){
  add("pending supplier exact source: "+m,exact(I.pending_sources[m],r.source));
  add("pending imports match literal source: "+m,eq(imports(I.pending_sources[m]),r.imports)&&eq(P.graph[m],r.imports));
  add("pending remains uncompiled with no object: "+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&(r.object===undefined||r.object===null));
  add("exact original parent plan: "+m,exact(I.parent_plans[m],P.parent_plan_origins[m])&&exact(I.parent_plans[m],r.source_plan));
  const parent=JSON.parse(I.parent_plans[m]);const oldRow=(parent.targets??[parent.target]).find(x=>x?.module===m);
  add("literal original pending target row: "+m,!!oldRow&&eq(r.original_row,oldRow));
 }
 const expectedNodes=[...names,...Object.keys(P.pending_providers),M],positions=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 add("142 nodes exactly selected",P.node_count===142&&P.target_count===1&&eq(Object.keys(P.graph).sort(),expectedNodes.sort()));
 add("complete distinct topological order",P.topological_order.length===142&&new Set(P.topological_order).size===142&&eq([...P.topological_order].sort(),[...expectedNodes].sort()));
 const roots=new Set(P.standard_roots),visited=new Set;let edges=0;
 for(const [m,ds]of Object.entries(P.graph)){add("topological resolved imports: "+m,ds.every(d=>roots.has(d)||(d in positions&&positions[d]<positions[m])));edges+=ds.filter(d=>!roots.has(d)).length;}
 function visit(m){if(roots.has(m)||visited.has(m))return;visited.add(m);for(const d of P.graph[m]??[])visit(d);}
 visit(M);add("minimal full transitive closure",eq([...visited].sort(),[...expectedNodes].sort()));
 add("exact217 project edges",edges===217&&P.project_import_edges===217);
 add("no new provider/native/ref action in plan",P.native_actions===0&&P.accepted_proof_replays===0&&P.object_reads===0&&P.ref_actions===0);


 const aliasModules={Ten:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",Nine:"P196.Actual196TwoFourteenPZeroAOneNineNineEleven",Core:"P196.Direct196Overflow.BFourFourteenFourteenElevenReturn"};
 const expectedAliases={Ten:["ng_cell","ng_old_inverse","growing_emission","ng_zero_zero_nine_bit","nongrowing_next_cut","growing_next_cut"],Nine:["five_fifteen_source_boundary","actual_two_seven_seven_growing_predecessor"],Core:["growing_four_fourteen_impossible"]};
 for(const [tag,module]of Object.entries(aliasModules)){
  const text=I.provider_sources[module]??I.pending_sources[module];
  const actual=[...new Set([...S.matchAll(new RegExp("reuse110"+tag+"\\[([A-Za-z0-9_]+)\\]","g"))].map(m=>m[1]))].sort();
  add("exact private alias set: "+tag,eq(actual,[...expectedAliases[tag]].sort()));
  add("official private-name mechanism: "+tag,S.includes("let supplier := "+String.fromCharCode(96)+module)&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  for(const name of expectedAliases[tag]){const found=(I.private_api_contracts[name]??[]).find(x=>x.module===(tag==="Core"?"PendingCore":module));
   add("complete private API type: "+tag+"."+name,!!found&&decl(text,name)===found.type&&found.type.startsWith("private theorem "+name));
  }
 }
 const publicAPIs=[
 ["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","growing_source_balance"],
 ["P196.Actual196FourteenSourceNineReturnSlice01","short_forward_nongrowing"],
 ["P196.Actual196FourteenSourceNineReturnSlice01","nongrowing_prefix"],
 ["P196.Actual196FourteenSourceNineReturnSlice05","growing_prefix_frame"],
 ["P196.Actual196FourteenSourceNineReturnSlice01","image_four"],
 ["P196.Actual196FourteenSourceNineReturnSlice01","forward_head_gt_ten_nongrowing"],
 ["P196.Foundations.LychrelDigitSums","folded_carry_transition"],
 ["P196.Foundations.LychrelDigitSums","carry_bounded"],
 ["P196.Foundations.LychrelDigitSums","canonical_admissible"],
 ["P196.Direct196Overflow.ZeroGapASecondActual","previous_columns"]
 ];
 for(const [m,n]of publicAPIs){const expected=I.private_api_contracts[n].find(x=>x.module===m);add("complete public API type: "+m+"."+n,!!expected&&decl(I.provider_sources[m],n)===expected.type&&expected.type.startsWith("theorem "+n));}
 const late=I.pending_sources["P196.Direct196Overflow.BFwdW3LateEightExclusions"];
 const neutral=I.pending_sources["P196.Direct196Overflow.BNeutralNineOneZero"];
 const low=I.pending_sources["P196.Direct196Overflow.BFiveTwelveLowFifthObstruction"];
 add("late lookup retains original100 time bound",norm(decl(late,"actual_late_eight_prefixes_excluded")).includes(norm("(ht : 100 ≤ t)"))&&late.includes("≠ [11,14,2] ∧")&&late.includes("≠ [11,14,11] ∧"));
 add("same-row late call at t-2",S.includes("(t-2) R z canZ (by omega)")&&S.includes("lateZ.1")&&S.includes("lateZ.2.1"));
 add("late selection occurs after complete a,b witness",S.indexOf("have a0 : a=0")>S.indexOf("middle_growing_ports qZ R")&&S.includes("a=0 ∨ a=1")&&S.includes("b=0 ∨ b=1"));
 add("low-fifth API exact guarded fifth4",norm(decl(low,"actual_five_twelve_bad_low_fifth_impossible")).includes(norm("(hL : 6 ≤ L)"))||norm(decl(low,"actual_five_twelve_bad_low_fifth_impossible")).includes(norm("(room : 6≤L)")));
 add("low-fifth call on same canonical oldest row",S.includes("(t-3) N b s (by omega) bbit canS bad")&&S.includes("wordPrefix qS 5=[5,12,10+5*b,12-10*b,4]"));
 add("neutral-nine public complete two-choice API",!!decl(neutral,"neutral_nine_one_zero_source_cases")&&neutral.includes("NgCell")&&norm(decl(neutral,"neutral_nine_one_zero_source_cases")).includes("x=4"));
 add("both neutral-nine alternatives kept before fifth4 elimination",norm(decl(S,"last_nongrowing_cases")).includes(norm("((q 4=4 ∧ carry q 5=0 ∧ carry q (N-5)=b) ∨ (b=0 ∧ q 4=9 ∧ carry q 5=1 ∧ carry q (N-5)=0))"))&&S.includes("rcases cases9 with ⟨fifth4,low5,far5⟩ | ⟨fifth9,low5,far5⟩"));
 add("neutral y9 excluded from generic old inverse calls",!/\[ng_old_inverse\][^\n]*\b9\b/.test(S));
 add("b1 ninth-output uses permitted zero-zero-nine API",S.includes("reuse110Ten[ng_zero_zero_nine_bit]")&&S.includes("(q 4) (carry q 5) (carry q (N-5)) 1 (by decide) cell4"));
 const wantedConj=[
 "Canonical (orbit 196 t) d L","wordPrefix (columnSum d L) 5=[4,14,14,15,11]","102≤t","11≤L",
 "K=L","101≤t-1","R+1=K","10≤R","100≤t-2","N=R","10≤N","99≤t-3",
 "Canonical (orbit 196 (t-1)) y K","Canonical (orbit 196 (t-2)) z R","Canonical (orbit 196 (t-3)) s N",
 "wordPrefix (columnSum y K) 5=[2,7,7,7,15]","wordPrefix (columnSum z R) 5=[11,5,2,5,9]","wordPrefix (columnSum s N) 5=[5,12,10,12,9]",
 "NoOverflow [4,14,14,15,11] (wordPrefix (columnSum y K) 5) 0 0",
 "OverflowTail [7,7,7,15] (segment (columnSum z R) 1 4) 11 1 1",
 "NoOverflow [11,5,2,5,9] (wordPrefix (columnSum s N) 5) 0 0",
 "(∀ i,i<L → nextColumns (columnSum y K) K i=columnSum d L i)",
 "(∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i)",
 "(∀ i,i<R → nextColumns (columnSum s N) N i=columnSum z R i)"
 ];
 for(const c of wantedConj)add("retained full predicate field: "+c,norm(predicate).includes(norm(c)));
 add("one shared existential row/width tuple",norm(predicate).includes(norm("∃ (y z s : Nat → Nat) (K R N : Nat),"))&&[...predicate.matchAll(/∃/g)].length===1);
 const rowSpecs=[
 {letter:"y",width:"K",mode:0,low:[0,0,0,0,1],far:[0,0,0,1,1],delay:[-1,-1,-1,-1,-1]},
 {letter:"z",width:"R",mode:1,low:[1,0,0,0,0],far:[0,0,0,1,1],delay:[1,5,2,6,0]},
 {letter:"s",width:"N",mode:0,low:[0,1,1,1,1],far:[1,1,1,0,0],delay:[-1,-1,-1,-1,-1]}
 ];
 const conj=predicate.split("∧").map(norm);let carryFields=0,cutFields=0;
 for(const row of rowSpecs){const q="columnSum "+row.letter+" "+row.width;
  add("same-row admissibility and mode "+row.letter,norm(predicate).includes(norm("Admissible "+row.width+" ("+q+")"))&&norm(predicate).includes(norm("carry ("+q+") "+row.width+"="+row.mode)));
  add("physical terminal reverse equation "+row.letter,norm(predicate).includes(norm("SevenColumn.carry ("+q+" 4) (carry ("+q+") ("+row.width+"-5))=carry ("+q+") ("+row.width+"-4)")));
  for(let i=1;i<=5;i++){
   const lower="carry ("+q+") "+i+"="+row.low[i-1],upper="carry ("+q+") ("+row.width+"-"+i+")="+row.far[i-1];
   add("exact lower carry "+row.letter+i,conj.includes(norm(lower)));carryFields++;
   add("exact far carry "+row.letter+i,conj.includes(norm(upper)));carryFields++;
   const cut="actualState "+row.width+" ("+q+") "+i+"=⟨"+[row.mode,row.low[i-1],row.far[i-1],row.delay[i-1],"true"].join(",")+"⟩";
   add("exact cut state "+row.letter+i,conj.includes(norm(cut)));cutFields++;
  }
 }
 add("all30 physical carry fields and15 cuts",carryFields===30&&cutFields===15&&[...predicate.matchAll(/\bactualState\b/g)].length===15);


 const sourceProofSteps=[
 "ZeroGapASecondActual.previous_columns t L d (by omega) can",
 "short_forward_nongrowing 4 [14,14,15,11]",
 "(reuse110Core[growing_four_fourteen_impossible] [14,15,11])",
 "first_nongrowing_ports qY K adY roomY zeroY imageY",
 "(t-1) K y (by omega) (by omega) canY head3Y",
 "show t-1-1=t-2 by omega","middle_width_ten qZ R b adZ roomZ bbit sourceZb",
 "ZeroGapASecondActual.previous_columns (t-2) R z (by omega) canZ",
 "show t-2-1=t-3 by omega","last_nongrowing_cases qS N b adS (by omega) bbit zeroS imageS",
 "have widthY : K=L","have widthS : N=R",
 "carry q (W-5)","show W-1-4=W-5 by omega",
 "exact ⟨can,head,late,by omega,y,z,s,K,R,N,"
 ];
 for(const step of sourceProofSteps)add("same-row proof linkage: "+step,norm(S).includes(norm(step)));
 add("whole main constructor carries all three raw witnesses and terminals",S.includes("zeroY,sourceY,rawY")&&S.includes("oneZ,selectedZ,rawZ")&&S.includes("zeroS,selectedS,rawS")&&S.includes("terminalY,Ycut1,Ycut2,Ycut3,Ycut4,Ycut5")&&S.includes("terminalZ,Zcut1,Zcut2,Zcut3,Zcut4,Zcut5")&&S.includes("terminalS,Scut1,Scut2,Scut3,Scut4,Scut5"));
 const scalar=new Function(I.scalar_checker.replace("export function runScalar","function runScalar")+";return runScalar;")()();
 for(const c of scalar.checks)add("independent scalar: "+c.name,c.pass,c.detail);
 function normalizedRows(rows){return rows.map(r=>({source:r.q,lower:r.l,far:r.far??r.h}));}
 add("author first-NG record agrees independently",eq(scalar.rows.first_ng,normalizedRows(E.first_ng)));
 add("author middle-G including actual final bit agrees independently",eq(scalar.rows.middle_g,normalizedRows(E.middle_g)));
 add("author final NG b0 record agrees independently",eq(scalar.rows.last_ng_b0,normalizedRows(E.last_ng_b0)));
 add("author final NG b1 record agrees independently",eq(scalar.rows.last_ng_b1,normalizedRows(E.last_ng_b1)));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196.late110.independent-actual-review-checks.v1",status:failures.length?"CHECK_FINDINGS":"PASS_SOURCE_API_ONLY_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,check_count:checks.length,checks,failures,scalar_summary:{passed:scalar.passed,failed:scalar.failed,rows:scalar.rows},derived:{accepted:136,pending:5,targets:1,nodes:142,project_import_edges:edges,full_theorems:1,predicates:1,physical_carry_fields:30,cuts:15,terminal_relations:3},nonblocking_width_remark:scalar.nonblocking_width_remark,native_actions:0,accepted_replays:0,provider_object_reads:0,ref_actions:0};
}
