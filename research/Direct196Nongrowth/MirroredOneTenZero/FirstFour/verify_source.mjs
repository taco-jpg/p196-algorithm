export function verifyOneTenZeroFirstFour(input) {
 const H=eval(input.hash_utility+";({pin:textPin})"),c=input.construction,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const build=eval(input.builder.replace("export function build","function build")+";build");
 const expand=eval(input.expander.replace("export function expandGoal","function expandGoal")+";expandGoal");
 const made=build(c),module=c.module;
 ck("exact source generation",made.source===input.source);ck("exact audit generation",made.audit===input.audit);
 ck("source byte/hash binding",same(H.pin(input.source),input.metadata.source));
 ck("audit byte/hash binding",same(H.pin(input.audit),input.metadata.audit));
 ck("three public endpoints",(input.source.match(/^theorem /gm)||[]).length===3);
 ck("three complete examples",(input.audit.match(/^example$/gm)||[]).length===3);
 ck("three source axiom queries",(input.source.match(/^#print axioms /gm)||[]).length===3);
 ck("three audit axiom queries",(input.audit.match(/^#print axioms /gm)||[]).length===3);
 ck("sole literal pending parent import",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit"]));
 ck("audit sole import",(input.audit.match(/^import .+$/gm)||[]).join("\n")==="import "+module);
 ck("no holes or custom axioms",!/\b(sorry|admit|native_decide|unsafe|run_tac|undefined)\b|^axiom\s/m.test(input.source));
 ck("no old Mathlib recursor",!input.source.includes("strong_induction_on"));
 ck("native0 qualification",input.metadata.status==="SOURCE_ONLY_UNCOMPILED"&&input.metadata.native_executions===0);
 function binders(args){
  let depth=0,start=0,names=[];
  for(let i=0;i<args.length;i++){
   if(args[i]==="("){if(depth++===0)start=i+1;}
   else if(args[i]===")"&&--depth===0){const b=args.slice(start,i),colon=b.indexOf(":");if(colon<0)throw Error("binder");names.push(...b.slice(0,colon).trim().split(/\s+/));}
  }
  if(depth)throw Error("binder depth");return names;
 }
 function declaration(s,n){
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error(n);
  const tail=s.slice(m.index+m[0].length),z=tail.search(/\n(?:private theorem|theorem|def|#print|end )/);
  return s.slice(m.index,z<0?s.length:m.index+m[0].length+z).trimEnd()+"\n\n";
 }
 function rawDef(s,n){
  const m=new RegExp("^def "+n+"\\b","m").exec(s);if(!m)throw Error(n);
  const tail=s.slice(m.index+m[0].length),z=tail.search(/\n(?:private theorem|theorem|def|#print|end )/);
  return s.slice(m.index,z<0?s.length:m.index+m[0].length+z).trimEnd()+"\n";
 }
 function expandRight(raw,definitions){
  const specs={};
  for(const [name,body] of Object.entries(definitions)){const at=body.indexOf(":=");if(at<0)throw Error(name);specs[name]={args:binders(body.slice(0,at)),body:body.slice(at+2).trim()};}
  const term=(s,at)=>{
   while(at<s.length&&/\s/.test(s[at]))at++;
   if(s[at]==="("){const start=at++;let d=1;while(d&&at<s.length){if(s[at]==="(")d++;if(s[at]===")")d--;at++;}if(d)throw Error("term");return [s.slice(start+1,at-1),at];}
   const m=/^[A-Za-z_0-9][A-Za-z0-9_'.]*/.exec(s.slice(at));if(!m)throw Error("term "+s.slice(at,at+30));return [m[0],at+m[0].length];
  };
  let out=raw;
  for(let guard=0;guard<2000;guard++){
   let pick=null;
   for(const name of Object.keys(specs)){const ms=[...out.matchAll(new RegExp("\\b"+name+"\\b","g"))],m=ms[ms.length-1];if(m&&(!pick||m.index>pick.at))pick={name,at:m.index};}
   if(!pick)return out;
   const spec=specs[pick.name],vals={};let at=pick.at+pick.name.length;
   for(const a of spec.args){const t=term(out,at);vals[a]=t[0];at=t[1];}
   const body=spec.body.replace(new RegExp("\\b("+spec.args.join("|")+")\\b","g"),a=>"("+vals[a]+")");
   out=out.slice(0,pick.at)+"("+body+")"+out.slice(at);
  }
  throw Error("right expansion limit");
 }
 const defs=input.audit_definitions,oldModule="P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit";
 const unfolds=Object.keys(defs).map(n=>(n==="OneTenZeroFourOrExit"?module+".":
 n==="OneOneOneNineReturn"?"P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen.":
 n==="MirroredSelectedExit"||n==="MirroredThirdRow"?"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.":oldModule+".")+n);
 for(let k=0;k<3;k++){
  const d=c.declarations[k],ns=binders(d.arguments),found=declaration(input.source,d.name);
  ck("literal public source "+d.name,found.trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public argument order "+d.name,ns.join(" ")===d.call_arguments);
  ck("public argument count "+d.name,ns.length===[13,16,20][k]);
  const ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("complete full type "+d.name,c.type_examples[k]===example);
  ck("metadata type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata declaration "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata count "+d.name,input.metadata.endpoints[k].argument_count===[13,16,20][k]);
  ck("audit complete application "+d.name,input.audit.includes("("+module+"."+d.name+" "+d.call_arguments+")"));
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 const required=["back_equation","growth_identity","zero_cut_upper","zero_cut_nine_bit","actual_three_equations","one_low_zero_back_tail","exit_not_nine"];
 ck("complete required literal copies",same(Object.keys(c.copied_helpers),required));
 for(const n of required){
  ck("whole parent helper "+n,c.copied_helpers[n]===declaration(input.contexts.parent_source,n));
  ck("whole body emitted "+n,declaration(input.source,n)===c.copied_helpers[n]);
  ck("single copied declaration "+n,(input.source.match(new RegExp("^(?:private )?theorem "+n+"\\b","gm"))||[]).length===1);
 }
 ck("parent source full pin",H.pin(input.contexts.parent_source).sha256==="b147a1f7a8019ffbc4f879c4a488eaca8ce662377d7f2a80d246b1b999e89896");
 ck("parent audit full pin",H.pin(input.contexts.parent_audit).sha256==="ae6f7427792cc2b9de790c650d783e29308a8b3f34e5023b1f5b7176d38f29d0");
 ck("metadata source parent binding",same(input.metadata.imports[0].source,H.pin(input.contexts.parent_source)));
 ck("genuine parent packet locator",input.metadata.imports[0].packet==="06da0a1f6a1ab6412ac44662ab63f59a895ea86b");
 ck("parent native pending explicit",input.metadata.imports[0].status.startsWith("SOURCE_ONLY"));
 for(const [n,raw] of Object.entries(input.parent_definitions)){
  ck("inherited audit definition "+n,defs[n]===raw);
  if(Object.prototype.hasOwnProperty.call(input.contexts.parent_construction.definitions,n))
    ck("parent physical definition "+n,rawDef(input.contexts.parent_source,n).trimEnd()===raw.trimEnd());
 }
 ck("one new definition only",same(Object.keys(c.definitions),["OneTenZeroFourOrExit"]));
 ck("exact new source definition",rawDef(input.source,"OneTenZeroFourOrExit").trimEnd()===c.definitions.OneTenZeroFourOrExit.trimEnd());
 ck("new audit definition exact",defs.OneTenZeroFourOrExit===c.definitions.OneTenZeroFourOrExit);
 const parentArgs=input.contexts.parent_construction.declarations[2].arguments;
 ck("whole original20 public premises unchanged",c.declarations[2].arguments===parentArgs);
 ck("public0 False conclusion",c.declarations[0].goal.trim()==="False");
 ck("public1 False conclusion",c.declarations[1].goal.trim()==="False");
 ck("whole selected certificate retained",c.declarations[2].goal.startsWith("    MirroredSelectedExit u L start selected ∧"));
 ck("whole same stop retained before refinement",c.declarations[2].goal.includes("∃ n, OneTenZeroPairedStop e u E L p selected n ∧"));
 ck("new refinement uses same n",c.declarations[2].goal.includes("OneTenZeroFourOrExit u L p selected n"));
 const final=c.declarations[2],z=c.definitions.OneTenZeroFourOrExit;
 ck("one parent finite application",(final.proof.match(/one_ten_zero_paired_first_departure/g)||[]).length===1);
 ck("exact20 parent application",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("same witness and original result first",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,?_⟩"));
 ck("no new finite induction",!final.proof.includes("induction"));
 ck("public consumer arithmetic isolated",!final.proof.includes("omega"));
 ck("strict U4 refinement",z.includes("(stop<selected ∧ u stop=4)"));
 ck("selected equality explicitly preserved",z.includes("(stop=selected ∧\n    ZeroBackExitRows"));
 ck("entire equality row predicate",z.includes("ZeroBackExitRows (u stop) (T stop) (R stop) (Q stop)"));
 ck("same stop formula",z.includes("let stop := p+2*n"));
 ck("unchanged equality constructor",final.proof.includes("exact Or.inr ⟨hEqual,hExitRows⟩"));
 ck("unchanged strict U4 constructor",final.proof.includes("exact Or.inl ⟨hStrict,hFour.1⟩"));
 ck("no unguarded global recurrence",!c.declarations.some(d=>/∀ (p|i),/.test(d.goal)));
 const priorDefinition=input.parent_definitions.OneTenZeroPairedStop;
 for(const text of ["OneTenZeroBoundaryProfile e u E L stop","u stop≠9","∀ r, r<n → OneTenZeroPairRecord","∀ j, p≤j → j<stop → ZeroBackNinePoint","u stop=4 → stop+1<selected"])
  ck("whole inherited field "+text,priorDefinition.includes(text));
 const names=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("unique source declarations",new Set(names).size===names.length);
 ck("public points precede dependent consumers",input.source.indexOf("theorem "+c.declarations[1].name)<input.source.indexOf("private theorem physical_strict_zero_impossible"));
 ck("consumer helpers precede final theorem",input.source.indexOf("private theorem physical_one_next_cover_impossible")<input.source.indexOf("theorem "+final.name));
 const zero=declaration(input.source,"zero_low_two_zero_backs_lower_nine");
 for(const token of ["(hLower : 9≤x)","(hTheta : theta≤1)","(hUB : 0=(x+eta)/10)","(hRB : 0=(r+phi)/10)","(hT : t=x%10+(x+eta)%10)","(hR : r=t%10+(t+theta)%10)",
 "have hUpper : x≤9 := zero_cut_upper x eta hUB","have hNine : x=9","zero_cut_nine_bit eta","have hTEighteen : t=18","have hMod : (18+theta)%10=8+theta","have hRUpper : r≤9"])
  ck("zero obstruction "+token,zero.includes(token));
 ck("zero point has no Q-cover premise",!c.declarations[0].arguments.includes("hCover")&&!zero.includes("hCover"));
 ck("zero point has actual weak four cuts",["(hUL : carry u i=0)","(hUB : carry u (L-i)=0)","(hTL : carry (nextColumns u L) i=0)","(hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)"].every(t=>c.declarations[0].arguments.includes(t)));
 ck("zero point imposes no Tback/Rlow premise",!c.declarations[0].arguments.includes("hTB")&&!c.declarations[0].arguments.includes("hRL"));
 const one=declaration(input.source,"zero_zero_one_upper_ten");
 for(const token of ["(hUpper : x≤10)","(hUB : 1=(x+eta)/10)","(hTB : 0=(t+theta)/10)","(hRB : 0=(r+phi)/10)","(hT : t=x%10+(x+eta)%10)","(hR : r=t%10+(t+theta)%10)","(hQ : q=(r+1)%10+(r+phi)%10)","one_low_zero_back_tail r q phi hPhi hRB hQ hCover","have hRLower : 4≤r","have hLower : 9≤x","by_cases hNine : x=9","have hEtaOne : eta=1","have hTNine : t=9","have hThetaZero : theta=0","have hREighteen : r=18","have hTen : x=10","have hMod : (10+eta)%10=eta","simpa only [hTen,hMod,Nat.zero_add] using hT","have hTMod : t%10=t","have hTBackMod : (t+theta)%10=t+theta"])
  ck("one obstruction "+token,one.includes(token));
 ck("one actual point all six ports",["(hUL : carry u i=0)","(hUB : carry u (L-i)=1)","(hTL : carry (nextColumns u L) i=0)","(hTB : carry (nextColumns u L) (L-i)=0)","(hRL : carry (nextColumns (nextColumns u L) L) i=1)","(hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)"].every(t=>c.declarations[1].arguments.includes(t)));
 ck("one actual point keeps all Q alternatives",[9,10,11,14].every(n=>c.declarations[1].arguments.includes("L i="+n)));
 for(const [k,count] of [[0,13],[1,16]]){
  const d=c.declarations[k];
  ck("actual equations consumed "+count,d.proof.includes("actual_three_equations u L i hu hi hU0 hT0 hR0"));
  ck("actual U equation alias "+count,d.proof.includes("change carry u (L-i)=(u i+eta)/10 at hUBEq"));
  ck("actual R equation alias "+count,d.proof.includes("change carry R (L-i)=(R i+phi)/10 at hRBEq"));
  ck("actual U emission alias "+count,d.proof.includes("change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF"));
  ck("actual T emission alias "+count,d.proof.includes("change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF"));
  ck("actual U low normalization "+count,d.proof.includes("rw [hUL,Nat.add_zero] at hTF"));
  ck("actual T low normalization "+count,d.proof.includes("rw [hTLow,Nat.add_zero] at hRF"));
  ck("all local branches use actual backs "+count,d.proof.includes("rw [hUB] at hUBEq")&&d.proof.includes("rw [hRBack] at hRBEq"));
 }
 ck("exact zero scalar call",c.declarations[0].proof.includes("zero_low_two_zero_backs_lower_nine (u i) (T i) (R i) eta theta phi\n    hLower hTheta hUBEq hRBEq hTF hRF"));
 ck("exact one scalar call",c.declarations[1].proof.includes("zero_zero_one_upper_ten (u i) (T i) (R i) (Q i) eta theta phi\n    hUpper hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover"));
 const ps=declaration(input.source,"physical_strict_zero_impossible");
 const po=declaration(input.source,"physical_one_next_cover_impossible");
 for(const [n,s] of [["strict zero",ps],["one",po]]){
  ck(n+" uses whole profile rows",s.includes("have hRows := hProfile.2.2.1"));
  ck(n+" uses whole profile incoming",s.includes("have hIncoming := hProfile.2.2.2.1"));
  ck(n+" room inherited",s.includes("have hRoom : p+1<E := hProfile.2.1"));
  ck(n+" room transferred to L",s.includes("following_fits_L p E L hEL hRoom"));
  ck(n+" actual SAME growth",s.includes("growth_identity e E (p+1) he heg (Nat.zero_lt_succ p) hRoom"));
  ck(n+" actual growth output rebound",s.includes("rw [heu (p+1) hNextL] at hGrowth"));
  ck(n+" predecessor index normalized",s.includes("simp only [Nat.add_sub_cancel] at hGrowth"));
 }
 ck("zero incoming E9/back0 actual",ps.includes("obtain ⟨hENine,hEBack⟩")&&ps.includes("rw [hENine,hEBack] at hGrowth"));
 ck("zero derived lower9",ps.includes("nine_zero_growth_lower (u (p+1)) (output e (p+1)) (carry e (E-(p+1))) hGrowth"));
 ck("zero full13 supplier call",ps.includes("u L (p+1) hu hNextL hU0 hT0 hR0 hUNext hUInner hTNext hRInner hLower"));
 ck("one keeps E0/E9 using common actual back",po.includes("obtain ⟨hEValue,_hELow⟩")&&po.includes("rw [hEValue] at hGrowth"));
 ck("one actual digit upper9",po.includes("have hDigit : output e (p+1)≤9 := output_bounded e (p+1)"));
 ck("one actual next E-back bound",po.includes("carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le _ _)"));
 ck("one derived upper10",po.includes("zero_nine_growth_upper (u (p+1)) (output e (p+1))\n      (carry e (E-p)) (carry e (E-(p+1))) hDigit hInner hGrowth"));
 ck("one full16 supplier call",po.includes("u L (p+1) hu hNextL hU0 hT0 hR0\n    hUNext hUInner hTNext hTInner hRNext hRInner hUpper hNextCover"));
 const next=declaration(input.source,"selected_next_cover");
 ck("selected inequality derived from Q9",next.includes("have hDifferent : p≠selected")&&next.includes("hExitNotNine"));
 ck("next equality alternative explicit",next.includes("by_cases hEqual : p+1=selected"));
 ck("next equality uses original selected cover",next.includes("exact Or.inr (by simpa only [hEqual] using hSelected)"));
 ck("next strict uses original prefix",next.includes("exact Or.inl (hPrefix (p+1) hNextStart hStrict)"));
 ck("ten prefix projections",final.proof.includes("hSelectedCopy.2.2.2.2.2.2.2.2.2.2"));
 ck("next cover supplied at SAME stop",final.proof.includes("start stop selected hStopStart hOrder hExitCases hPrefix hCurrentQ"));
 ck("one strict current Q9 from row",final.proof.includes("have hCurrentQ : MirroredThirdRow u L stop=9 := hOne.2.2.2.1"));
 ck("zero strict current Q9 from row",final.proof.includes("have hCurrentQ : MirroredThirdRow u L stop=9 := hZero.2.2.2.1"));
 ck("no A-base assumptions introduced",c.declarations.every(d=>!/\b(A|a|base)\b/.test(d.arguments)));
 const rows=input.rows;
 ck("input rows equal frozen parent",same(rows,input.expected_rows));
 const strictZero=rows.filter(r=>r[0]===0&&r[3]===9),oneRows=rows.filter(r=>r[0]===1);
 ck("strict zero unique original row",same(strictZero,[[0,1,4,9,0,1,0,0,0,0]]));
 ck("one unique original row",same(oneRows,[[1,4,9,9,1,0,0,0,0,1]]));
 ck("strict zero outgoing low000/back010",same(strictZero[0].slice(7),[0,0,0])&&same(strictZero[0].slice(4,7),[0,1,0]));
 ck("one outgoing low001/back100",same(oneRows[0].slice(7),[0,0,1])&&same(oneRows[0].slice(4,7),[1,0,0]));
 ck("all three equality rows kept",same(rows.filter(r=>r[3]!==9),[[0,1,4,10,0,1,1,0,0,0],[0,2,5,11,1,0,0,0,0,0],[0,2,6,14,1,1,1,0,0,0]]));
 ck("zero projection removes only Q9 row",declaration(input.source,"zero_strict_row_projection").includes("(hZero : x=0) (hQ : q=9)"));
 ck("one projection includes Q9",declaration(input.source,"one_row_projection").includes("t=4 ∧ r=9 ∧ q=9"));
 ck("E9 zero alias pin",input.parent_definitions.OneTenZeroIncomingValues.includes("x=0 ∧ value=9 ∧ beta=0 ∧ ell=1 ∧ alpha=1 ∧ gamma=0"));
 ck("E0 one alias pin",input.parent_definitions.OneTenZeroIncomingValues.includes("x=1 ∧ value=0 ∧ beta=0 ∧ ell=0"));
 ck("E9 one alias pin",input.parent_definitions.OneTenZeroIncomingValues.includes("x=1 ∧ value=9 ∧ beta=1 ∧ ell=1 ∧ alpha=1 ∧ gamma=1"));
 ck("common one E expression",declaration(input.source,"one_incoming_projection").includes("value=9*beta ∧ ell=beta"));
 ck("zero lower subtraction-free",declaration(input.source,"nine_zero_growth_lower").includes("x+10*0=digit+9+inner"));
 ck("one upper subtraction-free",declaration(input.source,"zero_nine_growth_upper").includes("x+10*back=digit+9*back+inner"));
 const findings=[
 "The two obstructions concern actual SAME-row carry equations, not free bits substituted into the public result.",
 "Strict U0/Q9 yields next low000/back010, whereas its selected-equality Q10/Q11/Q14 rows have different reflected carries and remain.",
 "The full inherited incoming result fixes E=9/back0 for strict U0, so actual E growth at the following interior column gives U>=9.",
 "At that following column U-back0 forces U=9 and its inner carry0; U-low0 then forces T=18.",
 "T-low0 and its actual inner carry<=1 force R>=16, contradicting R-back0. This point needs no Q cover.",
 "The U1 row yields next low001/back100 and retains both E0/back0 and E9/back1 incoming aliases.",
 "Both U1 aliases satisfy E=9*Eback. Actual E growth with digit<=9 and next reflected carry<=1 yields following U<=10.",
 "The copied exact R-low1/back0 table under Q in 9/10/11/14 gives R>=4.",
 "U-back1 with U<=10 leaves U9 or U10. U9 gives T9 then R18, contradicting R-back0.",
 "U10 gives T equal to its actual inner bit and hence R<=3, contradicting R>=4.",
 "The only next Q cover used is derived from the original selected certificate, with next=selected kept as a separate case.",
 "The public finite consumer calls the prior theorem once and returns the exact same selected certificate and the same witness n.",
 "The entire prior stop is retained, including all ordered pairs, each earlier actual nine point, all E aliases and the full U4 following result.",
 "Only the strict terminal alternative is strengthened from U0/U1/U4 to U4; every selected-equality row remains.",
 "All twenty original finite theorem premises are literal, and no actual caller premise or A-base hypothesis is added.",
 "All seven private supplier bodies are copied literally from the genuine 06da packet; no table is reclassified.",
 "The full imported audit expands every inherited predicate independently in both textual directions.",
 "The two actual points are defined before the consumers that invoke them, and the final proof uses isolated arithmetic helpers.",
 "This is complete source and executed static-data verification only; the module and its pending parent have no claimed native acceptance.",
 "No assignment search, provider original acquisition, kernel execution, ref mutation or actual orbit occurrence is part of this packet."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:3,arguments:[13,16,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:7,host_status:"CLOUD_ONLY_NO_HOST_EXECUTION"};
}
