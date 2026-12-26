export function verifyOneTenZeroControlledReturn(input) {
 const H=eval(input.hash_utility+";({pin:textPin})"),c=input.construction,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const build=eval(input.builder.replace("export function build","function build")+";build");
 const expand=eval(input.expander.replace("export function expandGoal","function expandGoal")+";expandGoal");
 const made=build(c),module=c.module;
 ck("exact source generation",made.source===input.source);ck("exact audit generation",made.audit===input.audit);
 ck("source byte/hash binding",same(H.pin(input.source),input.metadata.source));
 ck("audit byte/hash binding",same(H.pin(input.audit),input.metadata.audit));
 ck("two public endpoints",(input.source.match(/^theorem /gm)||[]).length===2);
 ck("two complete examples",(input.audit.match(/^example$/gm)||[]).length===2);
 ck("two source axiom queries",(input.source.match(/^#print axioms /gm)||[]).length===2);
 ck("two audit axiom queries",(input.audit.match(/^#print axioms /gm)||[]).length===2);
 ck("literal three pending imports",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroTenLink",
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenFollowingNine",
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenLowOneBoundary"]));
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
 ck("all47 fully qualified definitions",Object.keys(defs).length===47);
 ck("complete qualifier map",same(Object.fromEntries(Object.keys(defs).map(n=>[n,qualifier(n)])),input.qualifiers));
 for(let k=0;k<2;k++){
  const d=c.declarations[k],names=binders(d.arguments),ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("public literal source "+d.name,declaration(input.source,d.name).trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public full argument order "+d.name,names.join(" ")===d.call_arguments);
  ck("public19/20 argument count "+d.name,names.length===[19,20][k]);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  ck("complete generated example "+d.name,c.type_examples[k]===example);
  ck("metadata complete type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata exact name "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata19/20 count "+d.name,input.metadata.endpoints[k].argument_count===[19,20][k]);
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 ck("19 exact copied private bodies",Object.keys(c.copied_helpers).length===19&&same(Object.keys(c.copied_helpers),Object.keys(input.copy_origins)));
 for(const[n,raw]of Object.entries(c.copied_helpers)){
  ck("literal source helper "+n,raw===declaration(input.contexts[input.copy_origins[n]],n));
  ck("literal emitted helper "+n,raw===declaration(input.source,n));
 }
 for(const[n,pin]of Object.entries(input.context_pins))ck("context hash "+n,same(H.pin(input.contexts[n]),pin));
 const expected={
 strict_ten:"4f7561c6b7b384f58d2bb46f149b26f9945ea68b0e5689979b39885fe4dee6f1",
 paired_u14:"d0ad9ed07be22a6e71e63a42c625820c473892926f1962a4da5eb3f58d275069",
 following_nine:"1d478d0e2df5bfd176722b2b4f9ee11489f640f2e102db3a715700f22362fff4",
 one_low_boundary:"486bed337495b54ced63744de9faef4df37fad3016b587eac805110c9abc057f"};
 for(const[n,pin]of Object.entries(expected))ck("immutable required source "+n,H.pin(input.contexts[n]).sha256===pin);
 for(const [mod,ds]of Object.entries(input.definition_origins)){
  for(const[n,raw]of Object.entries(ds)){
   ck("exact inherited definition "+n,defs[n]===raw);
   ck("definition actual-source binding "+n,rawDef(input.definition_sources[mod],n).trimEnd()===raw.trimEnd());
  }
 }
 for(const[n,raw]of Object.entries(c.definitions))ck("exact new definition "+n,rawDef(input.source,n).trimEnd()===raw.trimEnd());
 ck("only2 new predicates",same(Object.keys(c.definitions),["SelectedOneLowControlledReturn","SixFifteenSelectedProfile"]));
 ck("following profile namespace-body identity",rawDef(input.contexts.following_nine,"OneLowNineFollowingProfile")===rawDef(input.contexts.one_low_boundary,"OneLowNineFollowingProfile"));
 ck("following profile audit b898 namespace",input.qualifiers.OneLowNineFollowingProfile==="P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenLowOneBoundary.OneLowNineFollowingProfile");
 ck("no ambiguous following open",!c.header.includes("open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenFollowingNine\n"));
 const point=c.declarations[0],final=c.declarations[1],parent=input.parent_construction.declarations[2];
 ck("whole32e parent goal preserved",final.goal.startsWith(parent.goal+" ∧\n"));
 ck("whole20 parent argument string preserved",final.arguments===parent.arguments);
 ck("same n and all parent results returned",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,hPosition,hFollowing,hNextRows,hTenLink,?_⟩"));
 ck("one old20 finite application",(final.proof.match(/one_ten_zero_paired_strict_ten_link/g)||[]).length===1);
 ck("old20 exact call",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("new arm original stop coordinates",final.goal.includes("(u (p+2*n)=4 → u ((p+2*n)+2)=10 → u 0=1 → u 1=7 →\n        (p+2*n)+3<selected →"));
 ck("old carry-u2 boundary retained",parent.goal.includes("OneTenZeroTenProfile")&&defs.StrictTenFifteenPoint.includes("(s+1=E ∧ carry u 2=1)"));
 ck("first-two prefix discharge only inside guard",final.proof.includes("(hTenLink hFour hTen) hFirst hSecond hStrict"));
 ck("same selected in appended result",final.goal.endsWith("SixFifteenSelectedProfile e u E L ((p+2*n)+3) selected)"));
 ck("same-start actual19 call",final.proof.includes("physical_six_fifteen_selected_continuation e u E L start ((p+2*n)+3) selected\n    he hu hEL heg heu hU0 hT0 hR0 hLaterStart hStrict hSelectedCopy hKnown"));
 ck("whole selected returned",point.goal==="    MirroredSelectedExit u L start selected ∧\n    SixFifteenSelectedProfile e u E L s selected");
 ck("whole known input",point.arguments.endsWith("(hKnown : StrictTenKnownContinuation e u E L s)"));
 ck("no global original-prefix premises",!point.arguments.includes("hTwo")&&!point.arguments.includes("hThree")&&!final.arguments.includes("hTwo")&&!final.arguments.includes("hThree"));
 const profile=c.definitions.SixFifteenSelectedProfile,ret=c.definitions.SelectedOneLowControlledReturn;
 const profileChecks=[
 ["known parent and no12","StrictTenKnownContinuation e u E L s ∧ u q≠12"],
 ["strict U11/U14","(q<selected ∧ (u q=11 ∨ u q=14))"],
 ["selected equality U13","(q=selected ∧ u q=13)"],
 ["actual U14 guard","(u q=14 → SelectedOneLowControlledReturn"]];
 for(const[n,t]of profileChecks)ck(n,profile.includes(t));
 const returnChecks=[
 ["whole all9 supplier","OneLowNineFollowingProfile e u E L q"],
 ["strict following and next equality order","q+1<selected ∧ q+2≤selected"],
 ["strict selected rank","selected-(q+2)<selected-s"],
 ["generic U2 collision","(q+2=E ∧ u 2=14)"],
 ["generic U3 collision","(q+3=E ∧ u 3=14)"],
 ["original prefix guard","(u 2=15 → u 3=11 →"],
 ["whole b898 profile","OneTenOneLowBoundaryProfile e u E L (q+2)"]];
 for(const[n,t]of returnChecks)ck(n,ret.includes(t));
 ck("no same-frame recurrence asserted",!ret.includes("OneTenZeroFrame")&&!ret.includes("∃"));
 const calls=[
 ["copied U12 contradiction","following_twelve_impossible e u E L start q selected he hu hEL heg heu\n      hU0 hT0 hR0 hQRoom hRows hIncoming hQStart hQBefore hSelected hTwelve"],
 ["old six-row position helper","one_low_positions (u q) (T q) (R q) (Q q)"],
 ["literal physical22","physical_eight_seventeen_one_low_following_nine\n      e u E L q he hu hEL heg heu hU0 hT0 hR0 hQRoom hEight.1 hEight.2\n      hUL hUB hTL hTB hRL hRB"],
 ["literal physical25","physical_one_ten_one_low_boundary\n      e u E L (q+2) he hu hEL heg heu (Nat.zero_lt_succ (q+1)) hFullRoom\n      hPrevious hLow hU0 hT0 hR0 hULNext hUBNext hTLNext hTBNext hRLNext hRBNext\n      hCover hNextCover"],
 ["literal room10","retained_fourteen_boundary_room\n        u L E q hu hEL hQRoom hFourteen hTwo hThree"],
 ["selected prefix10 projections","hSelected.2.2.2.2.2.2.2.2.2.2"],
 ["whole actual rows",":= hProfile.2.2.2.1"],
 ["whole actual incoming",":= hProfile.2.2.2.2"],
 ["q equality split","by_cases hEqual : q=selected"],
 ["q equality old exit","hPositions.2 hExitAt"],
 ["q strict original prefix","hPositions.1 (hPrefix q hQStart hStrict)"],
 ["actual E8/17 supply","one_low_incoming_fourteen e u E q hIncoming hFourteen"],
 ["definitionally equal following profile","have hFollowing : OneLowNineFollowingProfile e u E L q :="],
 ["whole following copied","have hFollowingCopy := hFollowing"],
 ["actual q strict","selected_nine_strict Q q selected hQBefore hExitCases hQq"],
 ["actual r strict","selected_nine_strict Q (q+1) selected hRBefore hExitCases hQFollowing"],
 ["next selected equality kept","have hDOrder : q+2≤selected := Nat.succ_le_of_lt hRStrict"],
 ["rank exact same s","rank_after_three s selected hDOrder"],
 ["explicit additional room","have hBoundaryFromRoom : q+3<E → OneTenOneLowBoundaryProfile"],
 ["current predecessor actual","simpa only [previous_after_two] using hEOneTen"],
 ["current E low actual","simpa only [previous_after_two] using hELowOneTen"],
 ["current cover including equality","selected_prefix_cover Q start (q+2) selected hDStart hDOrder hExitCases hPrefix"],
 ["next cover Q9 guard","have hNextCover : Q (q+2)=9 →"],
 ["next cover same selected","selected_next_cover Q start (q+2) selected hDStart hDOrder hExitCases hPrefix hNine"],
 ["complete result returned","exact ⟨hFollowing,hRStrict,hDOrder,hRank,hBoundaryOrCollision,hOriginalRoom⟩"]];
 for(const[n,t]of calls)ck(n,point.proof.includes(t));
 for(const n of ["physical_eight_seventeen_one_low_following_nine","physical_one_ten_one_low_boundary","retained_fourteen_boundary_room"])ck("single supplier call "+n,(point.proof.match(new RegExp(n,"g"))||[]).length===1);
 const supplierSpecs=[
 ["following_nine","physical_eight_seventeen_one_low_following_nine",22],
 ["one_low_boundary","physical_one_ten_one_low_boundary",25],
 ["one_low_boundary","retained_fourteen_boundary_room",10]];
 for(const [src,n,count]of supplierSpecs){
  const d=declaration(input.contexts[src],n),args=d.slice(d.indexOf("\n")+1,d.indexOf(" :\n"));
  ck("actual supplier arity "+n,binders(args).length===count);
 }
 ck("whole following result",declaration(input.contexts.following_nine,"physical_eight_seventeen_one_low_following_nine").includes(" :\n    OneLowNineFollowingProfile e u E L q := by"));
 const collision=declaration(input.source,"fourteen_room_or_prefix_collision");
 ck("SAME actual admissible reflection",collision.includes("have hMirror := hu.2.2.2.1 q hqL"));
 ck("both room boundary cases",collision.includes("have hCases : q+2=E ∨ q+3=E"));
 ck("actual reflected index2",collision.includes("have hIndex : L-1-q=2"));
 ck("actual reflected index3",collision.includes("have hIndex : L-1-q=3"));
 ck("both actual14 collisions",(collision.match(/hMirror.symm.trans hFourteen/g)||[]).length===2);
 ck("bounded Nat rank",declaration(input.source,"rank_after_three").includes("(h : s+3≤selected) : selected-(s+3)<selected-s"));
 const original=declaration(input.source,"strict_ten_known_from_original");
 ck("current equality retained before strict premise",original.includes("hCurrentEqual.1"));
 ck("next equality retained before strict premise",original.includes("hNextEqual.1"));
 ck("old full original-prefix discharge",original.includes("exact hFromOriginal hFirst hSecond"));
 ck("public proofs omega-free",c.declarations.every(d=>!/\bomega\b/.test(d.proof)));
 ck("no new finite induction",!/\binduction\b/.test(input.source));
 ck("new private helpers no scalar table",!/\bscalar\b|\binterval_cases\b/.test(c.private_helpers));
 ck("all direct imports pending",input.metadata.imports.every(x=>x.status.includes("PENDING")));
 ck("b898 raw report not claimed-created",input.metadata.imports[2].review_blob_computed_only==="d6d52b919f5b3b30c90556937a9b6cca723748aa");
 ck("frozen six inventory exact",same(H.pin(input.frozen_cohort.raw),input.frozen_cohort.pin)&&H.pin(input.frozen_cohort.raw).git_blob===input.frozen_cohort.blob);
 ck("new module outside frozen inventory",!input.frozen_cohort.raw.includes(module));
 const names=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(m=>m[1]);
 ck("unique declarations",names.length===new Set(names).size);
 const findings=[
 "The finite companion calls the entire strict-U10 parent once and retains the same n, selected certificate, ordered pairs, all prior results and both earlier selected equalities.",
 "The earlier carry-u2=1 room boundary remains in the whole old parent. The new arm uses its original-u0/u1 conditional discharge first.",
 "The physical point accepts the complete known E6/15 and low110/back101 profile, without a preceding U14 history.",
 "The exact private following_twelve_impossible proof and its complete helper dependencies are copied unchanged from reviewed59dc.",
 "Its actual E6/15 upper16 and existing admitted SeventeenNineFollowing endpoint force Q0 after hypothetical U12; the SAME selected cover excludes that row.",
 "The old position helper retains strict U11 or U14, or U13 at the same selected equality.",
 "The unresolved strict U11 arm retains its exact E5/14 and next low100/back101 fields in the whole parent profile.",
 "Only actual U14 triggers the return; its existing row supplies E8/17 and outgoing110/001.",
 "The exact22-argument following-nine endpoint returns the whole all9/E1-or10 profile at r=q+1.",
 "The following profile has literally identical bodies in a469 and b898. Definitional equality is explicit in the typed call; the audit consistently unfolds the b898 namespace.",
 "Q_q9 and Q_r9 derive r<selected and d=q+2<=selected from the same certificate; equality at d is preserved.",
 "The rank selected-d is strictly less than selected-s because d=s+3 and d<=selected.",
 "SAME admissible reflection exposes both possible room collisions: q+2=E with u2=14, or q+3=E with u3=14.",
 "Under q+3<E, the unchanged25-argument b898 boundary applies at d using the original selected cover and conditional next cover.",
 "Its entire filtered table, U3/U4/U9 alternatives, all E aliases and guarded U9 result are retained.",
 "The existing10-argument room endpoint removes the collisions from original u2=15 and u3=11; these stay conclusion-side guards.",
 "All original20 finite hypotheses remain unchanged; the existing carry-u2 boundary is not silently removed.",
 "All19 private copies and47 expanded definitions are byte-bound, and both complete audit renderers agree.",
 "No new table, assignment search, finite induction, unconditional recurrence, A-base descent or actual13 wrapper is added.",
 "The complete new source is native-pending; no native, provider original, ref or main action is performed.",
 "Frozen c571 remains unchanged and this source stays outside its six-module inventory."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:2,arguments:[19,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:0,host_status:"CLOUD_ONLY_NO_HOST_EXECUTION"};
}
