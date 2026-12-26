export function verifyOneTenZeroTenLink(input) {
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
 ck("literal two pending imports",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroNineLink",
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenAdvance"]));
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
 const defs=input.audit_definitions;
 function qualifier(n){
  if(Object.hasOwn(c.definitions,n))return module+"."+n;
  for(const [mod,ds]of Object.entries(input.definition_origins))if(Object.hasOwn(ds,n))return mod+"."+n;
  throw Error("definition origin "+n);
 }
 const unfolds=Object.keys(defs).map(qualifier);
 ck("all40 qualified audit definitions",Object.keys(defs).length===40);
 ck("qualified audit names exact",same(Object.fromEntries(Object.keys(defs).map(n=>[n,qualifier(n)])),input.qualifiers));
 for(let k=0;k<3;k++){
  const d=c.declarations[k],ns=binders(d.arguments),found=declaration(input.source,d.name);
  ck("literal public source "+d.name,found.trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public argument order "+d.name,ns.join(" ")===d.call_arguments);
  ck("public argument count "+d.name,ns.length===[3,20,20][k]);
  const ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  const call="("+module+"."+d.name+" "+d.call_arguments+")";
  const example="example\n"+ea+" :\n"+eg+" := by\n"+
    (k===0?"  exact "+call+"\n":"  simpa only ["+unfolds.join(",")+"] using\n    "+call+"\n");
  ck("complete full type "+d.name,c.type_examples[k]===example);
  ck("metadata type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata declaration "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata argument count "+d.name,input.metadata.endpoints[k].argument_count===[3,20,20][k]);
  ck("audit complete application "+d.name,input.audit.includes(call));
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 ck("exact20 private-copy set",Object.keys(c.copied_helpers).length===20&&same(Object.keys(c.copied_helpers),Object.keys(input.copy_origins)));
 for(const[n,raw]of Object.entries(c.copied_helpers)){
  const origin=input.contexts[input.copy_origins[n]];
  ck("whole literal origin "+n,raw===declaration(origin,n));
  ck("whole emitted helper "+n,declaration(input.source,n)===raw);
 }
 for(const[n,pin]of Object.entries(input.context_pins))ck("exact context "+n,same(H.pin(input.contexts[n]),pin));
 const mandatory={
 next_link:"bb77945cf424eedcf152778219414eb36adc1adf5bd6def74c0e8be798ee6c1c",
 paired_u14:"d0ad9ed07be22a6e71e63a42c625820c473892926f1962a4da5eb3f58d275069",
 zero_nine:"0afebc751238946cefcb15977eef574aba0b5ff9d880d8f88efaa1fc080894d0",
 no_ten:"7f0c931eba1d358784b64334ff3593b0d73a03bfb1ecf9629272e925aafde7f8",
 paired:"b147a1f7a8019ffbc4f879c4a488eaca8ce662377d7f2a80d246b1b999e89896"};
 for(const[n,pin]of Object.entries(mandatory))ck("immutable source pin "+n,H.pin(input.contexts[n]).sha256===pin);
 for(const [mod,ds]of Object.entries(input.definition_origins)){
  const src=input.definition_sources[mod];
  for(const[n,raw]of Object.entries(ds)){
   ck("exact inherited definition "+n,defs[n]===raw);
   ck("definition actual source "+n,rawDef(src,n).trimEnd()===raw.trimEnd());
  }
 }
 ck("only3 new profile definitions",same(Object.keys(c.definitions),["StrictTenKnownContinuation","StrictTenFifteenPoint","OneTenZeroTenProfile"]));
 for(const[n,raw]of Object.entries(c.definitions))ck("literal new definition "+n,rawDef(input.source,n).trimEnd()===raw.trimEnd());
 const delta=input.extension_delta;
 ck("extended helper original exact",delta.original===c.copied_helpers.matched_e_step);
 let forward=delta.original;
 for(const [k,[before,after]]of delta.replacements.entries()){
  ck("extension exact occurrence count "+k,forward.split(before).length-1===[1,2,1,1][k]);
  forward=forward.split(before).join(after);
 }
 ck("extension forward exact",forward===delta.repaired);
 let reverse=delta.repaired;
 for(const [before,after] of [...delta.replacements].reverse())reverse=reverse.split(after).join(before);
 ck("extension inverse exact",reverse===delta.original);
 ck("only4 helper substitutions",delta.replacements.length===4);
 ck("extended helper emitted exact",declaration(input.source,"matched_e_step_nine_limit").trimEnd()===delta.repaired.trimEnd());
 ck("extended helper binds existing c9 scalar",delta.repaired.includes("incoming_base_nine_limit (e i)")&&delta.repaired.includes("(hc9 : c≤9)"));
 const prefix=c.declarations[0],point=c.declarations[1],final=c.declarations[2],parent=input.parent_construction.declarations[1];
 ck("initial prefix no clock or R premise",prefix.arguments==="    (u : Nat → Nat) (hFirst : u 0=1) (hSecond : u 1=7)"&&prefix.goal==="    carry u 2=0");
 ck("initial carry1 recursion",prefix.proof.includes("change (u 0+0)/10=0\n    rw [hFirst]"));
 ck("initial carry2 recursion",prefix.proof.includes("change (u 1+carry u 1)/10=0\n  rw [hSecond,hOne]"));
 ck("prefix arithmetic0",Math.floor((1+0)/10)===0&&Math.floor((7+0)/10)===0);
 ck("same20 final arguments",final.arguments===parent.arguments);
 ck("entire previous goal retained",final.goal.startsWith(parent.goal+" ∧\n"));
 ck("same n selected and pair records",final.goal.includes("∃ n, OneTenZeroPairedStop e u E L p selected n"));
 ck("new arm guarded at same stop",final.goal.endsWith("(u (p+2*n)=4 → u ((p+2*n)+2)=10 →\n        OneTenZeroTenProfile e u E L (p+2*n) selected)"));
 ck("whole old result returned unchanged",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,hPosition,hFollowing,hNextRows,?_⟩"));
 ck("one original20 application",(final.proof.match(/one_ten_zero_paired_four_next_rows/g)||[]).length===1);
 ck("exact original20 argument order",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("exact new20 argument order",final.proof.includes("physical_one_ten_zero_strict_ten_link e u E L start (p+2*n) selected\n    he hu hEL heg heu hU0 hT0 hR0 hTTwo hStopStart hSelectedCopy\n    (hNextRows hFour) hTen"));
 ck("no original prefix added to old20 arguments",!final.arguments.includes("hFirst")&&!final.arguments.includes("hSecond"));
 ck("physical point whole parent",point.goal==="    MirroredSelectedExit u L start selected ∧\n    OneTenZeroNextRows e u E L p selected ∧\n    OneTenZeroTenProfile e u E L p selected");
 ck("physical point adds only actual U10 guard",point.arguments.endsWith("(hTen : u (p+2)=10)"));
 ck("physical point no R-low2 premise",!point.arguments.includes("hRTwo")&&!point.arguments.includes("hFirst")&&!point.arguments.includes("hSecond"));
 const profile=c.definitions.OneTenZeroTenProfile,fifteen=c.definitions.StrictTenFifteenPoint,known=c.definitions.StrictTenKnownContinuation;
 ck("E9/18 value transport preserved",profile.includes("e v=9+9*carry e (E-v)"));
 ck("E9/18 carry transport preserved",profile.includes("carry e (v+1)=carry e (E-v)"));
 ck("E9 lower alias preserved",profile.includes("(e v=9 ∧ carry e (E-v)=0 ∧ carry e (v+1)=0)"));
 ck("E18 upper alias preserved",profile.includes("(e v=18 ∧ carry e (E-v)=1 ∧ carry e (v+1)=1)"));
 ck("current selected equality Q10 retained",profile.includes("(v=selected ∧ Q v=10)"));
 ck("next selected equality all3 retained",profile.includes("(s=selected ∧ (Q s=10 ∨ Q s=11 ∨ Q s=14))"));
 ck("new physical result strict only",profile.includes("(s<selected ∧ StrictTenFifteenPoint"));
 ck("strict digits15/12/4/9",fifteen.includes("u s=15 ∧ T s=12 ∧ R s=4 ∧ Q s=9"));
 ck("strict actual next reflected101",fifteen.includes("carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=1"));
 ck("strict actual next low110",fifteen.includes("carry u (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0"));
 ck("strict matched E6/15",fifteen.includes("e s=6+9*carry e (E-s)")&&fifteen.includes("carry e (s+1)=carry e (E-s)"));
 ck("strict both E6/15 aliases",fifteen.includes("(e s=6 ∧")&&fifteen.includes("(e s=15 ∧"));
 ck("true endpoint room boundary retained",fifteen.includes("(s+1=E ∧ carry u 2=1)"));
 ck("low2 conditional retained",fifteen.includes("(carry u 2=0 → StrictTenKnownContinuation"));
 ck("original prefix conditional retained",fifteen.includes("(u 0=1 → u 1=7 → StrictTenKnownContinuation"));
 ck("whole existing23 result used",known==="def StrictTenKnownContinuation\n    (e u : Nat → Nat) (E L s : Nat) : Prop :=\n  s+2<E ∧ MirroredFourteenFollowingProfile e u E L s\n");
 ck("no stronger old U12 exclusion added",!known.includes("≠12")&&!fifteen.includes("≠12"));
 ck("selected prefix exact10 projections",point.proof.includes("hSelected.2.2.2.2.2.2.2.2.2.2"));
 ck("old two previous-E fields used",point.proof.includes("hEPrevious,hELow,_hAliases"));
 ck("E predecessor index normalized",point.proof.includes("simpa only [previous_after_two] using hEPrevious"));
 ck("actual growth output U10",point.proof.includes("rw [heu (p+2) hCurrentL,hTen]"));
 ck("base1 offset9 helper call",point.proof.includes("matched_e_step_nine_limit e E (p+2) 1 9 he"));
 ck("E9/18 actual bit bounded",point.proof.includes("carry_bounded e E he.2.2.1 (E-(p+2))"));
 ck("current equality explicitly split",point.proof.includes("by_cases hCurrentEqual : p+2=selected"));
 ck("current Q10 from table and selected exit",point.proof.includes("exit_ten (Q (p+2)) hQCases hExitAt"));
 ck("strict Q9 from SAME prefix",point.proof.includes("hPrefix (p+2) hCurrentStart hStrict"));
 ck("actual historical U10 strict row used",point.proof.includes("historical_strict_ten_projection u L (p+2) hRows hTen hQCurrentNine"));
 ck("following selected equality explicitly split",point.proof.includes("by_cases hNextEqual : p+3=selected"));
 ck("following strict Q9 from SAME prefix",point.proof.includes("hPrefix (p+3) hNextStart hNextStrict"));
 ck("strict scalar takes actual derived ports",point.proof.includes("hU0 hT0 hR0 hUNext hUBNext hTNext hTBNext hRNext hRBNext hQNextNine"));
 ck("matched second predecessor retained",point.proof.includes("simpa only [previous_after_three] using hEV.1"));
 ck("E9-to6 actual output equation",point.proof.includes("rw [heu (p+3) hNextL,hFifteen]"));
 ck("base9 offset6 helper call",point.proof.includes("matched_e_step e E (p+3) 9 6 he"));
 ck("actual U-back boundary proof called",point.proof.includes("one_back_boundary_or_room u E L (p+3) hEL hNextRoom hUBNext"));
 ck("interior T-back0 derives fullroom",point.proof.includes("next_room_from_t_zero T E L ((p+3)+1) hEL hInnerRoom hThetaZero hTTwo"));
 ck("following Q cover retains equality",point.proof.includes("selected_next_cover Q start (p+3) selected hNextStart hNextOrder"));
 ck("one exact23 physical call",(point.proof.match(/physical_mirrored_fourteen_e_only_rows/g)||[]).length===1);
 ck("all23 original arguments",point.proof.includes("physical_mirrored_fourteen_e_only_rows\n              e u E L (p+3) he hu hEL heg heu hU0 hT0 hR0\n              hFullRoom hES.1 hES.2\n              hUNextNext hEtaOne hTNextNext hThetaZero hRNextNext hPhiOne hCover"));
 const supplier=input.u14_construction.declarations[0],supplierRaw=declaration(input.contexts.paired_u14,supplier.name);
 ck("supplier23 literal complete header",supplierRaw.startsWith("theorem "+supplier.name+"\n"+supplier.arguments+" :\n"+supplier.goal+" := by\n"));
 ck("supplier exactly23 arguments",binders(supplier.arguments).length===23);
 ck("supplier requires no prior U14",!supplier.arguments.includes("u p=14")&&!supplier.arguments.includes("u (p+1)=14")&&!supplier.arguments.includes("hFourteen"));
 ck("supplier exact full following profile",supplier.goal==="    MirroredFourteenFollowingProfile e u E L p");
 ck("conditional boundary removed by U-low2",point.proof.includes("zero_two_removes_boundary u E (p+3)"));
 ck("actual prefix uses public witness lemma",point.proof.includes("hFromLowTwo (initial_low_two_zero u hFirst hSecond)"));
 const scalar=declaration(input.source,"strict_one_zero_zero_fifteen");
 ck("scalar conclusion Q9-only",scalar.includes("(hQ : 9=r%10+(r+phi)%10)")&&scalar.includes("x=15 ∧ t=12 ∧ r=4"));
 ck("scalar has no finite table",!/\brcases\b|\binterval_cases\b|\bnative_decide\b/.test(scalar));
 ck("R9 wrap explicitly separated",scalar.includes("have hRNotNine : r≠9")&&scalar.includes("(9 : Nat)=18"));
 ck("T9 wrap explicitly separated",scalar.includes("have hTNotNine : t≠9")&&scalar.includes("have hRNine : r=9"));
 ck("both T quotients explicit",scalar.includes("have hTDiv : t/10=1")&&scalar.includes("have hTBackDiv : (t+theta)/10=1"));
 ck("both U quotients explicit",scalar.includes("have hUDiv : (x+1)/10=1")&&scalar.includes("have hUBackDiv : (x+eta)/10=1"));
 ck("remainder normalization explicit",(scalar.match(/Nat.mod_add_div/g)||[]).length===4);
 const actual=declaration(input.source,"actual_strict_one_zero_zero_fifteen");
 ck("actual lower14 supplier no reproof",actual.includes("actual_one_low_two_reflected_carries_lower_fourteen\n    u L i hu hi hU0 hUL hUB hTB"));
 ck("actual admissible upper18 used",actual.includes("hLower (hu.2.2.1 i hi) hEta hTheta hPhi"));
 ck("actual local aliases typed",actual.includes("have hTLow : carry T i=0 := hTL")&&actual.includes("have hRBack : carry R (L-i)=0 := hRB"));
 ck("actual all9 same-row equations",actual.includes("actual_three_equations u L i hu hi hU0 hT0 hR0"));
 ck("actual no free public bits",!point.arguments.includes("eta")&&!point.arguments.includes("theta")&&!point.arguments.includes("phi"));
 ck("actual outgoing recursions explicit",(actual.match(/change \(/g)||[]).length===3);
 const boundary=declaration(input.source,"one_back_boundary_or_room");
 ck("boundary exact L-s2 identity",boundary.includes("have hIndex : L-s=2 := by omega"));
 ck("boundary preserves actual U-low2=1",boundary.includes("Or.inl ⟨hBoundary,by simpa only [hIndex] using hUB⟩"));
 const row=input.strict_row;
 ck("one supplied strict row exact",same(row,[15,12,4,9,1,0,1,1,1,0]));
 const [x,t,r,q,eta,theta,phi,ul,tl,rl]=row;
 ck("strict row U emission",(x+1)%10+(x+eta)%10===t);
 ck("strict row T emission",t%10+(t+theta)%10===r);
 ck("strict row R emission",r%10+(r+phi)%10===q);
 ck("strict row U reflected",Math.floor((x+eta)/10)===1);
 ck("strict row T reflected",Math.floor((t+theta)/10)===1);
 ck("strict row R reflected",Math.floor((r+phi)/10)===0);
 ck("strict row U outgoing",Math.floor((x+1)/10)===ul);
 ck("strict row T outgoing",Math.floor(t/10)===tl);
 ck("strict row R outgoing",Math.floor(r/10)===rl);
 ck("old historical row unchanged",same(input.historical_strict_ten_row,[10,1,4,9,1,1,0,1,0,0]));
 ck("historical strict Q typed before split",declaration(input.source,"historical_strict_ten_projection").includes("change nextColumns (nextColumns (nextColumns u L) L) L i=9 at hQ"));
 ck("pre-freeze alias source inverse",input.source.replace(input.alias_normalization.after,input.alias_normalization.before)===input.alias_normalization.original_source);
 ck("pre-freeze alias audit unchanged",same(H.pin(input.audit),input.alias_normalization.unchanged_audit));
 ck("pre-freeze normalization is not a native failure",input.alias_normalization.native_failure_claim===false);
 ck("source-only imported statuses",input.metadata.imports.every(x=>x.status.includes("PENDING")));
 ck("public proofs omega-free",c.declarations.every(d=>!/\bomega\b/.test(d.proof)));
 ck("no new finite induction",!/\binduction\b/.test(input.source));
 ck("no native or actual wrapper scope",input.metadata.native_executions===0&&!input.metadata.scope.new_actual_wrapper);
 ck("frozen cohort actual pin",same(H.pin(input.frozen_cohort.raw),input.frozen_cohort.pin));
 ck("frozen cohort unchanged c571",H.pin(input.frozen_cohort.raw).git_blob===input.frozen_cohort.blob&&input.frozen_cohort.blob==="c5715540d4c9c0dfc74f2d3f4618757dbcefdc7b");
 ck("new source outside frozen inventory",!input.frozen_cohort.raw.includes(module));
 const allNames=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("unique declarations",new Set(allNames).size===allNames.length);
 const findings=[
 "The old finite theorem is called once, returning the same n, selected certificate, ordered pair records, position and every old conditional result.",
 "The physical extension keeps the entire OneTenZeroNextRows parent and assumes only its actual U10 arm.",
 "The existing E1/10 matched frame gives E9/18 at v=p+2, using a literal c<=9 supplier and a four-substitution transport copy.",
 "Current equality v=selected retains Q_v10, with no following-column assertion.",
 "When v<selected, the original prefix supplies Q_v9 and the existing historical row gives actual next low100/back110.",
 "The next equality s=selected retains all Q10/11/14 alternatives without a new scalar table.",
 "Only s<selected supplies Q_s9. The actual lower14 endpoint and SAME three equations give U15/T12/R4/Q9.",
 "The deductive Q9-only scalar separates both R9 and T9 wraps, and normalizes all four quotient/remainder relations explicitly.",
 "Actual carries give outgoing low110/back101; no free public carry parameters are substituted.",
 "The same E growth transports matched E9/18 to matched E6/15, retaining both aliases.",
 "The genuine room alternative s+1=E implies actual carry u2=1 and remains in the generic result.",
 "In the other room arm, actual outgoing T-back0 plus retained T-low2=1 derives s+2<E.",
 "The next Q cover is derived from the same selected certificate and includes its equality case.",
 "The exact23-argument physical_mirrored_fourteen_e_only_rows endpoint is reused, with its complete result.",
 "That supplier does not require preceding U14. No such history is imported, and its U12 row is not silently excluded.",
 "A separate public3-argument lemma derives carry u2=0 from u0=1 and u1=7 by the two actual carry recursions.",
 "Both carry-u2-zero and original-prefix discharges are conclusions, so the original20 finite hypotheses stay unchanged.",
 "The source adds no A-base descent, replacement witness, recurrence, giant actual13 wrapper, native execution or provider/ref action.",
 "All20 private copies and all40 expanded definitions are bound to exact prior sources. Both audit renderers agree on all3 complete public types.",
 "The fixed strict row is checked only as a consistency witness. No assignment search, finite census or native proof acceptance is claimed.",
 "This source remains uncompiled, and both direct imports retain their explicit pending statuses. Frozen c571 is unchanged."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:3,arguments:[3,20,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:1,
 host_status:"CLOUD_ONLY_NO_HOST_EXECUTION"};
}
