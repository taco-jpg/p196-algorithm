export function verifyElevenAdvance(input) {
 const H=eval(input.hash_utility+";({pin:textPin})"),c=input.construction,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const build=eval(input.builder.replace("export function build","function build")+";build");
 const expand=eval(input.expander.replace("export function expandGoal","function expandGoal")+";expandGoal");
 const made=build(c),module=c.module;
 ck("exact source generation",made.source===input.source);
 ck("exact full audit generation",made.audit===input.audit);
 ck("source exact pin",same(H.pin(input.source),input.metadata.source));
 ck("audit exact pin",same(H.pin(input.audit),input.metadata.audit));
 ck("three public endpoints",(input.source.match(/^theorem /gm)||[]).length===3);
 ck("three complete audit examples",(input.audit.match(/^example$/gm)||[]).length===3);
 ck("three source axiom queries",(input.source.match(/^#print axioms /gm)||[]).length===3);
 ck("three audit axiom queries",(input.audit.match(/^#print axioms /gm)||[]).length===3);
 ck("exact two direct imports",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroControlledReturn",
 "import P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing"]));
 ck("audit sole target import",(input.audit.match(/^import .+$/gm)||[]).join("\n")==="import "+module);
 ck("no holes or new axioms",!/\b(sorry|admit|native_decide|unsafe|run_tac|undefined)\b|^axiom\s/m.test(input.source));
 ck("no historical unavailable recursor",!input.source.includes("strong_induction_on"));
 ck("source-only native0",input.metadata.status==="SOURCE_ONLY_UNCOMPILED"&&input.metadata.native_executions===0);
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
 ck("54 complete predicate definitions",Object.keys(defs).length===54);
 ck("exact qualified audit map",same(Object.fromEntries(Object.keys(defs).map(n=>[n,qualifier(n)])),input.qualifiers));
 ck("seven new predicates",Object.keys(c.definitions).length===7);
 for(let k=0;k<c.declarations.length;k++){
  const d=c.declarations[k],names=binders(d.arguments),ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("literal declaration "+d.name,declaration(input.source,d.name).trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("full argument order "+d.name,names.join(" ")===d.call_arguments);
  ck("15/20/20 argument count "+d.name,names.length===[15,20,20][k]);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent conclusion expansion "+d.name,expandRight(d.goal,defs)===eg);
  ck("complete example "+d.name,c.type_examples[k]===example);
  ck("metadata full example "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata name "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata count "+d.name,input.metadata.endpoints[k].argument_count===[15,20,20][k]);
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 ck("24 literal private copies",Object.keys(c.copied_helpers).length===24);
 ck("complete helper origin map",same(Object.keys(c.copied_helpers).sort(),Object.keys(input.copy_origins).sort()));
 for(const[n,raw]of Object.entries(c.copied_helpers)){
  ck("original helper body "+n,raw===declaration(input.contexts[input.copy_origins[n]],n));
  ck("emitted helper body "+n,raw===declaration(input.source,n));
 }
 for(const[n,pin]of Object.entries(input.context_pins))ck("full context pin "+n,same(H.pin(input.contexts[n]),pin));
 const expected={
  controlled_return:"b15f13ac48241ae3d4c50f9db32f0db6e1981d7a55585817433482e56a8cfa8e",
  strict_ten:"4f7561c6b7b384f58d2bb46f149b26f9945ea68b0e5689979b39885fe4dee6f1",
  accepted_seventeen_following:"7751909effb0e632aae6c2f8204810f3d49f91eb7c77e8bf6c2e0aa946e52889",
  lower_helpers:"10c75470a64e9b163a664cf64dbf151735b7a3e2671f6d278d09ed9f6e5c37dc",
  no_ten:"7f0c931eba1d358784b64334ff3593b0d73a03bfb1ecf9629272e925aafde7f8"
 };
 for(const[n,sha]of Object.entries(expected))ck("required immutable context "+n,H.pin(input.contexts[n]).sha256===sha);
 for(const[mod,ds]of Object.entries(input.definition_origins)){
  const source=input.contexts[input.definition_source_keys[mod]];
  ck("definition source module "+mod,source.includes("namespace "+mod+"\n"));
  for(const[n,raw]of Object.entries(ds)){
   ck("inherited literal definition "+n,defs[n]===raw);
   ck("source-bound inherited definition "+n,rawDef(source,n).trimEnd()===raw.trimEnd());
  }
 }
 for(const[n,raw]of Object.entries(c.definitions))ck("new literal predicate "+n,rawDef(input.source,n).trimEnd()===raw.trimEnd());
 const allNames=[...input.source.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],at:m.index}));
 for(const item of allNames){
  const body=declaration(input.source,item.name);
  for(const dep of allNames){
   if(dep.name===item.name)continue;
   if(new RegExp("\\b"+dep.name+"\\b").test(body))ck("declaration order "+item.name+" -> "+dep.name,dep.at<item.at);
  }
 }
 const contextPrivate=new Set(Object.values(input.contexts).flatMap(s=>[...s.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1])));
 const localNames=new Set(allNames.map(x=>x.name));
 ck("all referenced context private helpers declared locally",[...contextPrivate].every(n=>localNames.has(n)||!new RegExp("\\b"+n+"\\b").test(input.source)));
 const ex=c.declarations[0],point=c.declarations[1],final=c.declarations[2],parent=input.parent_declaration;
 ck("full parent declaration bound",declaration(input.contexts.controlled_return,parent.name).trimEnd()===("theorem "+parent.name+"\n"+parent.arguments+" :\n"+parent.goal+" := by\n"+parent.proof).trimEnd());
 ck("whole finite20 argument string unchanged",final.arguments===parent.arguments);
 ck("whole finite20 conclusion prefix unchanged",final.goal.startsWith(parent.goal+" ∧\n"));
 ck("same selected and n returned",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,hPosition,hFollowing,hNextRows,hTenLink,hControlled,?_⟩"));
 ck("one exact parent call",(final.proof.match(/one_ten_zero_paired_controlled_return/g)||[]).length===1);
 ck("parent full20 call",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("whole direct parent result preserved",point.goal.startsWith(input.parent_point.goal+" ∧\n"));
 ck("direct point adds only existing T-low2",point.arguments===input.parent_point.arguments.replace("    (hStart : start≤s)","    (hTTwo : carry (nextColumns u L) 2=1)\n    (hStart : start≤s)"));
 ck("one exact parent physical19 call",point.proof.includes("e u E L start s selected he hu hEL heg heu hU0 hT0 hR0\n      hStart hBefore hSelected hKnown"));
 ck("same start and strict index",final.proof.includes("physical_six_fifteen_eleven_continuation e u E L start ((p+2*n)+3) selected"));
 ck("no new finite prefix hypotheses",!final.arguments.includes("u 1=7")&&!final.arguments.includes("u 0=1"));
 ck("original prefix remains conclusion-side guard",final.goal.includes("u 0=1 → u 1=7 →"));
 ck("new strict U11 guard is conclusion-side",final.goal.includes("(p+2*n)+3<selected → u (((p+2*n)+3)+1)=11 →"));
 ck("actual R-back premise not invented for exclusion",!ex.arguments.includes("(hRB"));
 ck("exclusion exact lower7 and SAME cover",ex.arguments.includes("(hLower : 7≤u i)")&&ex.arguments.includes("L i=14)"));
 ck("exclusion public wrapper exact15 call",ex.proof==="  exact one_zero_one_zero_backs_impossible "+ex.call_arguments+"\n");
 ck("no private scalar bits in public interfaces",c.declarations.every(d=>!d.arguments.includes("eta")&&!d.arguments.includes("theta")&&!d.arguments.includes("phi")));
 const entry=c.definitions.ElevenOneLowEntry,strict=c.definitions.ElevenOneLowStrictPoint;
 const rows=c.definitions.OneLowThreeBackFollowingRows,ret=c.definitions.ElevenControlledFourteen;
 const advance=c.definitions.ElevenSelectedAdvancedFrame,profile=c.definitions.ElevenSelectedFollowingProfile;
 const original=c.definitions.ElevenOriginalSelectedResult;
 const clauses=[
 ["entry matched previous E5/14",entry,"e (j-1)=5+9*carry e (E-(j-1))"],
 ["entry current U low/back11",entry,"carry u j=1 ∧ carry u (L-j)=1"],
 ["entry current T low/back00",entry,"carry T j=0 ∧ carry T (L-j)=0"],
 ["entry current R low/back01",entry,"carry R j=0 ∧ carry R (L-j)=1"],
 ["strict U11/T4/R9/Q9",strict,"u j=11 ∧ T j=4 ∧ R j=9 ∧ Q j=9"],
 ["strict outgoing backs111",strict,"carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧\n  carry R (L-(j+1))=1"],
 ["strict outgoing lows100",strict,"carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0"],
 ["strict matched E6/15",strict,"e j=6+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j)"],
 ["following actual Q9",rows,"R k=9 ∧ Q k=9"],
 ["following U14 retained",rows,"(u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0"],
 ["following U16 retained before room",rows,"(u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1"],
 ["U16 exact mismatched E9",rows,"e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0"],
 ["U16 exact inner1 and prior6",rows,"carry e (E-(k+1))=1 ∧ e (k-1)=6"],
 ["return room is explicit",ret,"k+1<E"],
 ["return actual U14/T9/R9/Q9",ret,"u k=14 ∧ T k=9 ∧ R k=9 ∧ Q k=9"],
 ["return outgoing backs011",ret,"carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧\n  carry R (L-(k+1))=1"],
 ["return outgoing lows100",ret,"carry u (k+1)=1 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0"],
 ["return both E8/17",ret,"(e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)"],
 ["same next order",advance,"k+1≤selected"],
 ["strict selected-rank reduction",advance,"selected-(k+1)<selected-s"],
 ["next strict Q9",advance,"(k+1<selected ∧ Q (k+1)=9)"],
 ["next selected equality",advance,"(k+1=selected ∧ (Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14))"],
 ["current selected equality",profile,"(j=selected ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14))"],
 ["current strict point",profile,"j<selected ∧ ElevenOneLowStrictPoint"],
 ["room collision retained",profile,"(k+1=E ∧ (u 1=14 ∨ u 1=16))"],
 ["original second coefficient discharges room",profile,"(u 1=7 → ElevenSelectedAdvancedFrame"],
 ["whole new profile retained in prefix specialization",original,"ElevenSelectedFollowingProfile e u E L s selected ∧"]
 ];
 for(const[n,s,t]of clauses)ck(n,s.includes(t));
 const local=name=>declaration(input.source,name);
 const shadow=local("actual_low_one_zero_zero_three_backs");
 ck("accepted private shadow helper unchanged",c.copied_helpers.bounded_low_one_zero_one_scalar===declaration(input.contexts.accepted_seventeen_following,"bounded_low_one_zero_one_scalar"));
 ck("shadow expression retains original R-low1",shadow.includes("((R k+1)%10+(R k+carry R (L-(k+1)))%10)"));
 ck("shadow hypothesis reflexive",shadow.includes("hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack rfl"));
 ck("actual R-low0 distinct",shadow.includes("(hRL : carry (nextColumns (nextColumns u L) L) k=0)"));
 ck("actual Q9 derived separately",shadow.includes("simpa only [hRNine,hRLow,hPhiOne] using hQ"));
 ck("accepted mismatching public point not called",!input.source.includes("actual_low_one_zero_one_back_one_following"));
 const exc=local("one_zero_one_zero_backs_impossible");
 ck("exact lower-eight helper used",exc.includes("lower_eight_from_seven (u i) (T i)"));
 ck("actual U9 and T9 force R18",exc.includes("have hREighteen : R i=18"));
 ck("Q17/18 actual contradiction retains Q cover",exc.includes("change Q i=9+(18+carry R (L-(i+1)))%10 at hQ")&&exc.includes("rcases hCover with h | h | h | h <;> omega"));
 const five=local("physical_five_one_low_nine");
 ck("two-row deduction uses actual carries",five.includes("one_zero_zero_nine_scalar (u j) (T j) (R j)"));
 ck("U13 carries passed to exact contradiction",five.includes("hU0 hT0 hR0 hUNext hUI hTNext hTI hRNext hLower hNextCover"));
 ck("U13 matched E8/17 derived",five.includes("matched_e_step e E j 5 8"));
 ck("U13 lower7 from actual E growth",five.includes("growth_lower_seven (u (j+1)) (output e (j+1)) (e j)"));
 ck("U11 matched E6/15 derived",five.includes("matched_e_step e E j 5 6"));
 const follow=local("physical_six_three_back_following");
 ck("following upper16 from matched E6/15",follow.includes("matched_growth_upper (u k) (output e k)")&&follow.includes("(carry e (E-k)) 6 hDigit hBack hGrowth"));
 ck("following exact actual six cuts",follow.includes("hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper"));
 ck("U14 E8/17 transport",follow.includes("matched_e_step e E k 6 8"));
 ck("U16 actual E mismatch transport",follow.includes("matched_six_sixteen_incoming e E k he hk0 hkE heg"));
 const no16=local("three_back_sixteen_impossible_with_room");
 ck("source-reviewed NoTen exact9 call",no16.includes("u L (k+1) hu hNextL hU0 hUNext hUI hTI"));
 ck("U16 exclusion requires actual next room",no16.includes("(hU0 : carry u L=0) (hRoom : k+1<E)"));
 ck("E9/back1 forces next upper9",no16.includes("rw [hPred,heu (k+1) hNextL,hENine,hEBack] at hGrowth"));
 const boundary=local("successor_boundary_from_value");
 ck("room collision uses actual symmetry",boundary.includes("have hMirror := hu.2.2.2.1 k hkL"));
 ck("room collision identifies exact index1",boundary.includes("have hIndex : L-1-k=1"));
 ck("room derived before selected strict split",point.proof.indexOf("next_room_from_t_zero")<point.proof.indexOf("by_cases hJEqual"));
 ck("all selected-prefix projections exact10",point.proof.includes("hSelected.2.2.2.2.2.2.2.2.2.2"));
 ck("final original u1 applied rather than assumed",final.proof.includes("hOriginal hSecond"));
 ck("no new A-base contract",c.declarations.every(d=>!d.arguments.includes("(a :")&&!d.arguments.includes("(base :")));
 ck("no return to original paired frame asserted",!ret.includes("OneTenZeroFrame")&&!advance.includes("OneTenZeroFrame"));
 ck("new source outside frozen six",!JSON.parse(input.frozen_cohort.raw).topological_rows.some(r=>r.module===module));
 ck("frozen c571 hash unchanged",same(H.pin(input.frozen_cohort.raw),input.frozen_cohort.pin)&&input.frozen_cohort.blob==="c5715540d4c9c0dfc74f2d3f4618757dbcefdc7b");
 const suppliedRows=[
  {tag:"strict-low100-back101-11",x:11,t:4,r:9,q:9,ul:1,tl:0,rl:0,ub:1,tb:0,rb:1,e:1,h:1,f:1,next:[1,0,0]},
  {tag:"strict-low100-back101-13",x:13,t:7,r:14,q:9,ul:1,tl:0,rl:0,ub:1,tb:0,rb:1,e:0,h:0,f:1,next:[1,0,1]},
  {tag:"shadow-low100-back111-14",x:14,t:9,r:9,q:9,ul:1,tl:0,rl:0,ub:1,tb:1,rb:1,e:0,h:1,f:1,next:[1,0,0]},
  {tag:"shadow-low100-back111-16",x:16,t:14,r:9,q:9,ul:1,tl:0,rl:0,ub:1,tb:1,rb:1,e:1,h:1,f:1,next:[1,1,0]}
 ];
 for(const r of suppliedRows){
  ck(r.tag+" U reflected",Math.floor((r.x+r.e)/10)===r.ub);
  ck(r.tag+" T reflected",Math.floor((r.t+r.h)/10)===r.tb);
  ck(r.tag+" R reflected",Math.floor((r.r+r.f)/10)===r.rb);
  ck(r.tag+" T emission",(r.x+r.ul)%10+(r.x+r.e)%10===r.t);
  ck(r.tag+" R emission",(r.t+r.tl)%10+(r.t+r.h)%10===r.r);
  ck(r.tag+" Q emission",(r.r+r.rl)%10+(r.r+r.f)%10===r.q);
  ck(r.tag+" next lows",same([Math.floor((r.x+r.ul)/10),Math.floor((r.t+r.tl)/10),Math.floor((r.r+r.rl)/10)],r.next));
 }
 for(const phi of [0,1])ck("actual low101 U9/T9/R18 Q outside cover phi"+phi,![9,10,11,14].includes((18+1)%10+(18+phi)%10));
 ck("U16 actual E9/back1 output9/low0",9+10*0===9+0&&Math.floor((9+1)/10)===1&&16+10*0===9+6+1);
 ck("accepted helper original shadow Q is0 for both supplied rows",suppliedRows.slice(2).every(r=>(r.r+1)%10+(r.r+r.f)%10===0));
 const findings=[
 "All public hypotheses are actual admissibility, clocks, row relations and the retained selected certificate; no free carry-bit interface replaces them.",
 "The copied accepted scalar uses its exact original shadow Q expression; actual R-low0 gives Q9 separately.",
 "The public accepted low101 theorem is not applied at low100.",
 "The strict low100/back101 Q9 split is deductive and retains both rows before the next-column obstruction.",
 "The U13 row yields matched E8/17, next low101/back001 and an actual lower7; exact lower-eight reuse forces Q17/18 outside the SAME selected cover.",
 "T-back0 and original T-low2 derive j+1<E before any strict/equality split.",
 "Selected equality at j is retained without imposing Qj9.",
 "The surviving U11 row gives matched E6/15 and next low100/back111.",
 "The following upper16 is derived from the actual E growth equation.",
 "The accepted scalar retains U14 and U16 before the next-room argument.",
 "U14 gives matched E8/17 and outgoing low100/back011.",
 "U16 gives mismatched E9/back1/next-low0/inner1 and previous E6/back0.",
 "With actual next room, U16 forces next U at least14 via the reviewed NoTen point but at most9 via E growth.",
 "Without that room, the exact boundary gives u1=14 or16; the generic theorem preserves it.",
 "The original u1=7 guard removes only this boundary, with no new finite public premise.",
 "The same selected index and original n/ordered pairs are returned verbatim.",
 "The strict result reduces selected-minus-position by four from s and preserves equality at the new frontier.",
 "The new frontier low100/back011 is distinct from low010/back101 and from OneTenZeroFrame; no recurrence is asserted.",
 "Both E aliases remain throughout; no A-base history or descent assumption is introduced.",
 "All54 predicate definitions have full source provenance and two independent type-expansion orders agree.",
 "Only the four supplied U/T/R rows and two supplied terminal Q substitutions are evaluated; no assignment or orbit search is performed.",
 "This is an executed static source/reproduction check, not a Lean elaboration, same-object replay or native acceptance."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.author_static_source_review.v1",status:failed.length?"FAIL_STATIC_SOURCE_ONLY":"PASS_STATIC_SOURCE_ONLY",
 module,source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:3,argument_counts:[15,20,20],
 checks_total:checks.length,checks_passed:checks.length-failed.length,failed,checks,
 mathematical_findings:findings,findings_count:findings.length,
 exact_supplied_rows:suppliedRows,assignment_search:false,native_executions:0,accepted:false,
 frozen_cohort_unchanged:input.frozen_cohort.blob};
}
