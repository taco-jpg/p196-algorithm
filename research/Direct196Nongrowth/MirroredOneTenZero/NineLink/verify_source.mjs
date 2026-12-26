export function verifyOneTenZeroNineLink(input) {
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
 ck("literal two pending imports",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroFourFollowing",
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete"]));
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
 ck("qualified audit names exact",same(Object.fromEntries(Object.keys(defs).map(n=>[n,qualifier(n)])),input.qualifiers));
 for(let k=0;k<2;k++){
  const d=c.declarations[k],ns=binders(d.arguments),found=declaration(input.source,d.name);
  ck("literal public source "+d.name,found.trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public argument order "+d.name,ns.join(" ")===d.call_arguments);
  ck("public argument count20 "+d.name,ns.length===20);
  const ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("complete full type "+d.name,c.type_examples[k]===example);
  ck("metadata type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata declaration "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata count20 "+d.name,input.metadata.endpoints[k].argument_count===20);
  ck("audit complete application "+d.name,input.audit.includes("("+module+"."+d.name+" "+d.call_arguments+")"));
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 const required=["back_equation","growth_identity","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases","next_room_from_t_zero","inside_E_fits_L","exit_not_nine","selected_next_cover","start_before_stop","start_advance_two","strictly_before","one_cut_lower"];
 ck("complete14 literal copy set",same(Object.keys(c.copied_helpers),required));
 for(const n of required){
  const origin=required.indexOf(n)<8?input.contexts.four_following:
    ["exit_not_nine","selected_next_cover","start_before_stop"].includes(n)?input.contexts.first_four:
    n==="one_cut_lower"?input.contexts.historical:input.contexts.paired;
  ck("literal origin "+n,c.copied_helpers[n]===declaration(origin,n));
  ck("whole emitted helper "+n,declaration(input.source,n)===c.copied_helpers[n]);
 }
 for(const[n,pin]of Object.entries(input.context_pins))ck("exact context "+n,same(H.pin(input.contexts[n]),pin));
 ck("correct complete current source",H.pin(input.contexts.complete).sha256==="5bb9770684691e9592083de4dd3e636bf8372aca9d7b1bee00ea2a5c18ca4ae9");
 ck("correct historical point source",H.pin(input.contexts.historical).sha256==="70887184fa0445705cac62fc5ca9dbc5595e802a67d2c8a9525e755aac282b4a");
 ck("correct four following source",H.pin(input.contexts.four_following).sha256==="bc1e989fcfdeb555f8bfaa7e39cef73cbb695c86d8c5cd69899c178acb0da28a");
 ck("historical native status pending",input.metadata.literal_suppliers[0].status==="SOURCE_REVIEWED_NATIVE_PENDING");
 ck("complete native status pending",input.metadata.imports[1].status==="SOURCE_REVIEWED_NATIVE_PENDING");
 for(const [mod,ds]of Object.entries(input.definition_origins)){
  const src=input.definition_sources[mod];
  for(const[n,raw]of Object.entries(ds)){
   ck("exact inherited definition "+n,defs[n]===raw);
   ck("definition bound to actual source "+n,rawDef(src,n).trimEnd()===raw.trimEnd());
  }
 }
 ck("two new definitions only",same(Object.keys(c.definitions),["OneTenZeroControlledNine","OneTenZeroNextRows"]));
 for(const[n,raw]of Object.entries(c.definitions))ck("literal new definition "+n,rawDef(input.source,n).trimEnd()===raw.trimEnd());
 const parent=input.parent_construction.declarations[1],point=c.declarations[0],final=c.declarations[1];
 ck("same20 final public arguments",final.arguments===parent.arguments);
 ck("same selected and whole old stop",final.goal.startsWith("    MirroredSelectedExit u L start selected ∧\n    ∃ n, OneTenZeroPairedStop e u E L p selected n ∧"));
 ck("whole old position retained",final.goal.includes("OneTenZeroFourOrExit u L p selected n ∧"));
 ck("whole old conditional result retained",final.goal.includes("(u (p+2*n)=4 → OneTenZeroFourFollowing e u E L (p+2*n)) ∧"));
 ck("new result retains same stop and guard",final.goal.includes("(u (p+2*n)=4 → OneTenZeroNextRows e u E L (p+2*n) selected)"));
 ck("one original20 call",(final.proof.match(/one_ten_zero_paired_first_four_following/g)||[]).length===1);
 ck("exact old20 application",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("old payload returned before new guard",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,hPosition,hFollowing,?_⟩"));
 ck("original stop margin reused",final.proof.includes("hStop.2.2.2.2.2.2 hFour"));
 ck("new start derived at same stop",final.proof.includes("start_before_stop start p n hStart"));
 ck("exact20 physical call",final.proof.includes("physical_one_ten_zero_four_next_rows e u E L start (p+2*n) selected\n    he hu hEL heg heu hU0 hT0 hR0 hTTwo hStopStart hMargin hSelectedCopy\n    (hFollowing hFour)"));
 const result=c.definitions.OneTenZeroNextRows,guard=c.definitions.OneTenZeroControlledNine;
 ck("complete following parent in new profile",result.includes("OneTenZeroFourFollowing e u E L p ∧"));
 ck("derived order room and bounds retained",result.includes("p+2≤selected ∧ p+3<E ∧ 9≤u (p+2) ∧ u (p+2)≤11"));
 ck("whole historical five rows returned",result.includes("HistoricalZeroOneOneRows u L (p+2)"));
 ck("strict U9 or U10 preserved",result.includes("(p+2)<selected ∧ (u (p+2)=9 ∨ u (p+2)=10)"));
 ck("selected U10/Q10 preserved",result.includes("u (p+2)=10 ∧ Q (p+2)=10"));
 ck("selected U11/Q11-or14 preserved",result.includes("u (p+2)=11 ∧ (Q (p+2)=11 ∨ Q (p+2)=14)"));
 ck("controlled link needs actual U9",result.includes("(u (p+2)=9 → OneTenZeroControlledNine"));
 ck("matched E8/17 value",guard.includes("e (p+2)=8+9*carry e (E-(p+2))"));
 ck("matched E next carry",guard.includes("carry e (p+3)=carry e (E-(p+2))"));
 ck("both E8 and E17 aliases",guard.includes("e (p+2)=8 ∧")&&guard.includes("e (p+2)=17 ∧"));
 ck("following selected order retained",guard.includes("p+3≤selected"));
 const selected=declaration(input.contexts.complete,"physical_eight_seventeen_zero_one_one_selected");
 const selectedGoal=selected.slice(selected.indexOf(" :\n")+3,selected.indexOf(" := by")).replace(/\bi\b/g,"(p+3)");
 ck("entire29arg selected supplier result retained",guard.includes(selectedGoal));
 const oldPoint=declaration(input.contexts.historical,"physical_low_zero_one_one_back_one_zero_zero");
 const oldGoal=oldPoint.slice(oldPoint.indexOf(" :\n")+3,oldPoint.indexOf(" := by"));
 ck("historical whole result predicate exact",input.definition_origins["P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen"].HistoricalZeroOneOneRows.trimEnd()===
 "def HistoricalZeroOneOneRows (u : Nat → Nat) (L i : Nat) : Prop :=\n"+oldGoal+"\n".trimEnd());
 ck("physical whole selected certificate returned",point.goal.startsWith("    MirroredSelectedExit u L start selected ∧"));
 ck("actual following fields used",point.proof.includes("obtain ⟨_hOld,hCurrentE,_hUFour,_hTNine,_hRNine,hPreQNine,\n    hUB,hTB,hRB,hUL,hTL,hRL,hEPrevious,hELow,_hAliases⟩"));
 ck("actual next room internally derived",point.proof.includes("next_room_from_t_zero T E L (p+2) hEL hCurrentE hTB hTTwo"));
 ck("current selected cover includes equality",point.proof.includes("selected_next_cover Q start (p+1) selected hPreStart\n      (Nat.le_of_lt hBefore) hExitCases hPrefix hPreQNine"));
 ck("original selected prefix ten projections",point.proof.includes("hSelected.2.2.2.2.2.2.2.2.2.2"));
 ck("E predecessor normalized",point.proof.includes("simpa only [previous_after_two] using hEPrevious"));
 ck("actual E growth upper",point.proof.includes("growth_identity e E (p+2) he heg")&&point.proof.includes("rw [heu (p+2) hCurrentL,hPrevious] at hGrowth"));
 ck("upper11 from E1/10",point.proof.includes("one_frame_upper_eleven (u (p+2))"));
 ck("actual Uback lower9",point.proof.includes("one_cut_lower (u (p+2)) (carry u (L-((p+2)+1))) hUInner hUBack"));
 ck("exact17 old table call",point.proof.includes("physical_low_zero_one_one_back_one_zero_zero\n      u L (p+2) hu hCurrentL hU0 hT0 hR0\n      hUL hUB hTL hTB hRL hRB hLower hUpper hCover"));
 ck("first table call once",(point.proof.match(/physical_low_zero_one_one_back_one_zero_zero/g)||[]).length===1);
 ck("strict equality classification uses exact rows",point.proof.includes("historical_position (u (p+2)) (Q (p+2)) (p+2) selected"));
 ck("U9 exact projection",point.proof.includes("historical_nine_projection u L (p+2) hRows hNine"));
 ck("E1-to8 actual supplier",point.proof.includes("matched_e_step e E (p+2) 1 8 he"));
 ck("selected differs from new Q9",point.proof.includes("have hDifferent : p+2≠selected")&&point.proof.includes("hSelectedNotNine"));
 ck("strict selected bound then next order",point.proof.includes("after_strict_two p selected hStrict"));
 ck("restricted prefix derives from original",point.proof.includes("hPrefix j (Nat.le_trans hNextStart hAfter) hBeforeSelected"));
 ck("exact29 controlled selected call",point.proof.includes("physical_eight_seventeen_zero_one_one_selected\n      e u E L (p+3) selected he hu hEL heg heu\n      (Nat.zero_lt_succ (p+2)) hNextE hNextPrevious hNextLow\n      hU0 hT0 hR0 hUNext hUAt hTNext hTAt hRNext hRAt hTTwo\n      hNextOrder hSelected.2.1 hExitCases hNextPrefix"));
 ck("controlled complete call once",(point.proof.match(/physical_eight_seventeen_zero_one_one_selected/g)||[]).length===1);
 ck("public proofs omega-free",c.declarations.every(d=>!d.proof.includes("omega")));
 ck("no new finite induction",!input.source.includes("induction"));
 ck("no scalar row reproof",!input.source.includes("private theorem five_rows_scalar"));
 const expected=[[9,9,9,9,1,0,0,0,1,1],[10,1,4,9,1,1,0,1,0,0],[10,1,4,10,1,1,1,1,0,0],[11,2,5,11,0,0,0,1,0,0],[11,2,6,14,0,1,1,1,0,0]];
 ck("same five supplied rows",same(input.rows,expected));
 for(const [k,row]of expected.entries()){
  const[x,t,r,q,eta,theta,phi,ul,tl,rl]=row;
  ck("supplied row"+k+" three emissions",x%10+(x+eta)%10===t&&(t+1)%10+(t+theta)%10===r&&(r+1)%10+(r+phi)%10===q);
  ck("supplied row"+k+" three reflected carries",Math.floor((x+eta)/10)===1&&Math.floor((t+theta)/10)===0&&Math.floor((r+phi)/10)===0);
  ck("supplied row"+k+" three outgoing carries",Math.floor(x/10)===ul&&Math.floor((t+1)/10)===tl&&Math.floor((r+1)/10)===rl);
 }
 const allNames=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("unique declarations",new Set(allNames).size===allNames.length);
 const findings=[
 "The new point retains the entire four-following profile and the same selected certificate.",
 "At p+2, the actual ports are low011/back100 and the preceding E profile is matched1/10.",
 "The original selected margin p+1<selected gives p+2<=selected, retaining equality.",
 "Actual E growth with output<=9 and actual reflected carry<=1 gives U<=11; actual U-back1 gives U>=9.",
 "The complete17-argument historical point is reused literally, with all five correlated rows returned.",
 "The historical point is source-reviewed but remains native pending; no acceptance is inferred from importability.",
 "Strict current positions retain U9 and U10; selected equality retains U10/Q10 and U11/Q11-or14.",
 "No U10 contradiction is claimed. Its strict and equality rows remain intact.",
 "Only the actual U9 arm triggers the controlled continuation.",
 "That row preserves outgoing011/100; the exact matched transport with base1/offset8 gives E8/17 and matching E low.",
 "The next room is derived internally from actual T-back0 and original T-low2=1.",
 "Current Q9 gives strict inequality to the same selected index; the next selected order and restricted original prefix are derived.",
 "The unchanged29-argument complete selected boundary theorem applies to that exact next E8/17 and011/100 frame.",
 "Its entire result is retained, including the full U14 profile and next strict/equality alternatives.",
 "The final theorem preserves the old stop, old refinement, old conditional following result, every pair and the original witness n.",
 "No A-base descent, replacement witness, unconditional loop, or actual13 wrapper is introduced.",
 "All14 copied helpers and all34 audit definitions are byte-bound; both full20-argument audits expand independently.",
 "This is source/data verification only. Only the five supplied rows were evaluated; no assignment search, native or provider/ref action occurred."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:2,arguments:[20,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:5,host_status:"CLOUD_ONLY_NO_HOST_EXECUTION"};
}
