export function verifyOneTenZeroFourFollowing(input) {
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
 ck("sole literal pending parent import",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroFirstFour"]));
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
 const unfolds=Object.keys(defs).map(n=>(n==="OneTenZeroFourFollowing"?module+".":
 n==="OneTenZeroFourOrExit"?"P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroFirstFour.":
 n==="OneOneOneNineReturn"?"P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen.":
 n==="MirroredSelectedExit"||n==="MirroredThirdRow"?"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.":
 "P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit.")+n);
 for(let k=0;k<2;k++){
  const d=c.declarations[k],ns=binders(d.arguments),found=declaration(input.source,d.name);
  ck("literal public source "+d.name,found.trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public argument order "+d.name,ns.join(" ")===d.call_arguments);
  ck("public argument count "+d.name,ns.length===[14,20][k]);
  const ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("complete full type "+d.name,c.type_examples[k]===example);
  ck("metadata type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata declaration "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("metadata count "+d.name,input.metadata.endpoints[k].argument_count===[14,20][k]);
  ck("audit complete application "+d.name,input.audit.includes("("+module+"."+d.name+" "+d.call_arguments+")"));
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 const required=["back_equation","growth_identity","zero_cut_upper","zero_cut_nine_bit","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases","one_ten_zero_incoming_values","next_room_from_t_zero","zero_back_four_projection","zero_incoming_projection","zero_low_nine_scalar","physical_zero_low_nine_impossible","nine_zero_growth_lower","following_fits_L"];
 ck("complete16 exact copied helper set",same(Object.keys(c.copied_helpers),required));
 for(const n of required){
  const origin=["zero_low_nine_scalar","physical_zero_low_nine_impossible"].includes(n)?input.contexts.accepted_p13:
    ["zero_incoming_projection","nine_zero_growth_lower","following_fits_L"].includes(n)?input.contexts.first_four:input.contexts.paired;
  ck("literal supplier copy "+n,c.copied_helpers[n]===declaration(origin,n));
  ck("whole body in new source "+n,declaration(input.source,n)===c.copied_helpers[n]);
  ck("single declaration "+n,(input.source.match(new RegExp("^(?:private )?theorem "+n+"\\b","gm"))||[]).length===1);
 }
 for(const n of ["back_equation","zero_cut_upper","zero_cut_nine_bit"])
  ck("accepted P13 helper dependency identical "+n,declaration(input.contexts.accepted_p13,n)===c.copied_helpers[n]);
 ck("paired context pin",H.pin(input.contexts.paired).sha256==="b147a1f7a8019ffbc4f879c4a488eaca8ce662377d7f2a80d246b1b999e89896");
 ck("first-four context pin",H.pin(input.contexts.first_four).sha256==="d22866ceaa46d1963c9e0c631383f84c8e84093537c1c1f6b050fc5841b21a31");
 ck("accepted P13 source pin",H.pin(input.contexts.accepted_p13).sha256==="24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25");
 ck("direct source guard",same(input.metadata.imports[0].source,H.pin(input.contexts.first_four)));
 ck("genuine direct packet",input.metadata.imports[0].packet==="cd75a4622c7b760c9b6d9ff64c53ff12a8893203");
 ck("pending source dependency explicit",input.metadata.imports[0].status.startsWith("SOURCE_ONLY"));
 for(const[n,raw]of Object.entries(input.parent_definitions))ck("whole inherited audit definition "+n,defs[n]===raw);
 ck("one new predicate",same(Object.keys(c.definitions),["OneTenZeroFourFollowing"]));
 ck("new predicate literal",rawDef(input.source,"OneTenZeroFourFollowing").trimEnd()===c.definitions.OneTenZeroFourFollowing.trimEnd());
 ck("new predicate audit binding",defs.OneTenZeroFourFollowing===c.definitions.OneTenZeroFourFollowing);
 const point=c.declarations[0],final=c.declarations[1],result=c.definitions.OneTenZeroFourFollowing;
 ck("whole original20 premise identity",final.arguments===input.parent_construction.declarations[2].arguments);
 ck("physical whole input profile returned",point.goal.startsWith("    OneTenZeroBoundaryProfile e u E L p ∧"));
 ck("whole original following result retained",result.includes("ZeroBackFourNext e u E L p ∧ p+2<E"));
 for(const token of ["u (p+1)=4","T (p+1)=9","R (p+1)=9","Q (p+1)=9",
 "carry u (L-(p+2))=1","carry T (L-(p+2))=0","carry R (L-(p+2))=0",
 "carry u (p+2)=0","carry T (p+2)=1","carry R (p+2)=1",
 "e (p+1)=1+9*carry e (E-(p+1))","carry e (p+2)=carry e (E-(p+1))",
 "e (p+1)=1 ∧ carry e (E-(p+1))=0 ∧ carry e (p+2)=0",
 "e (p+1)=10 ∧ carry e (E-(p+1))=1 ∧ carry e (p+2)=1"])
  ck("exact returned field "+token,result.includes(token));
 ck("no 111000 loop claim",!result.includes("OneTenZeroFrame"));
 ck("only finite same witness added",final.goal.includes("∃ n, OneTenZeroPairedStop e u E L p selected n ∧\n      OneTenZeroFourOrExit u L p selected n ∧"));
 ck("U4 addition remains conditional",final.goal.includes("(u (p+2*n)=4 → OneTenZeroFourFollowing e u E L (p+2*n))"));
 ck("same selected certificate retained",final.goal.startsWith("    MirroredSelectedExit u L start selected ∧"));
 ck("one exact parent application",(final.proof.match(/one_ten_zero_paired_first_four_or_exit/g)||[]).length===1);
 ck("exact20 parent call",final.proof.includes("e u E L start p selected he hu hEL heg heu\n      hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected"));
 ck("old stop and position returned first",final.proof.includes("refine ⟨hSelectedCopy,n,hStop,hPosition,?_⟩"));
 ck("physical supplier at same stop",final.proof.includes("physical_one_ten_zero_four_following e u E L (p+2*n)\n    he hu hEL heg heu hU0 hTTwo hProfile hFour"));
 ck("public proofs omega-free",c.declarations.every(d=>!d.proof.includes("omega")));
 ck("no new induction",!final.proof.includes("induction"));
 const physical=declaration(input.source,"physical_three_two_impossible");
 ck("same actual two input",physical.includes("(hTwo : u q=2)"));
 ck("actual predecessor3 base retained",physical.includes("(hPrevious : e (q-1)=3+9*carry e (E-(q-1)))"));
 ck("actual matched E low retained",physical.includes("(hELow : carry e q=carry e (E-(q-1)))"));
 ck("no free next bits",physical.includes("(hUNext : carry u (q+1)=0)")&&physical.includes("(hUInner : carry u (L-(q+1))=0)")&&physical.includes("(hTInner : carry (nextColumns u L) (L-(q+1))=0)"));
 ck("original column equation orientation",physical.includes("have hColumn := column_equation e q")&&physical.includes("rw [hELow] at hColumn"));
 ck("subtraction-free negative offset",declaration(input.source,"three_two_balance").includes("value+beta+1=0+10*low"));
 ck("old scalar reused at zero",physical.includes("one_ten_zero_incoming_values 0 (e q)")&&physical.includes("hBalance (Or.inl rfl)"));
 ck("no fake array used for scalar reuse",!physical.includes("fun ")&&!physical.includes("Admissible E ("));
 ck("actual source bound18",physical.includes("(he.2.2.1 q hqE)"));
 ck("four actual E carry bounds",["have hAlpha :","have hBeta :","have hGamma :","have hEll :"].every(t=>physical.includes(t)));
 ck("derived E9/back0",physical.includes("obtain ⟨hENine,hEBack⟩")&&physical.includes("rw [hENine,hEBack] at hNextGrowth"));
 ck("derived following lower9",physical.includes("nine_zero_growth_lower (u (q+1)) (output e (q+1))"));
 ck("exact accepted10 argument impossible point",physical.includes("physical_zero_low_nine_impossible u L (q+1) hu hNextL hU0\n    hUNext hUInner hTInner hLower"));
 ck("no next Q-cover in U2 contradiction",!physical.includes("hCover"));
 ck("existing P13 result consumed whole",point.proof.includes("have hP13 := hFourNext.2.2.2.2.2")&&point.proof.includes("obtain ⟨hRNine,hQNine,hTInner,hRInner,hUNext,hRNext,hCases⟩ := hP13"));
 ck("same first row projection",point.proof.includes("zero_back_four_projection (u p) (T p) (R p) (Q p)"));
 ck("room follows current T-back0 at next",point.proof.includes("next_room_from_t_zero T E L (p+1) hEL hNextE hTAtNext hTTwo"));
 ck("whole existing four result",point.proof.includes("have hFourNext : ZeroBackFourNext e u E L p := hProfile.2.2.2.2.2 hFour"));
 ck("only U2 arm removed",point.proof.includes("rcases hCases with ⟨hTwo,_hTFour,hUInner,_hTNext⟩ | ⟨hUFour,hTNine,hUInner,hTNext⟩"));
 ck("U4 E-base1 transport exact",point.proof.includes("matched_e_step e E (p+1) 3 1 he (Nat.zero_lt_succ p) hNextE heg"));
 ck("both E1/E10 aliases",point.proof.includes("matched_aliases (e (p+1)) (carry e (E-(p+1)))"));
 ck("full14-field supplier returned",point.proof.includes("⟨hProfile,hFourNext,hNextNextE,hUFour,hTNine,hRNine,hQNine,\n      hUInner,hTInner,hRInner,hUNext,hTNext,hRNext,hE.1,hE.2,hAliases⟩"));
 const rows=input.p13_rows;
 ck("only two supplied P13 rows",same(rows,[[2,4,9,9,0,0,0,0,0,1],[4,9,9,9,1,0,0,0,1,1]]));
 for(const [i,r]of rows.entries()){
  const[x,t,rval,q,eta,theta,phi,ul,tl,rl]=r;
  ck("P13 supplied row"+i+" emission",(x%10+(x+eta)%10===t)&&((t+1)%10+(t+theta)%10===rval)&&((rval+1)%10+(rval+phi)%10===q));
  ck("P13 supplied row"+i+" reflected cuts",Math.floor((x+eta)/10)===0&&Math.floor((t+theta)/10)===0&&Math.floor((rval+phi)/10)===0);
  ck("P13 supplied row"+i+" outputs",Math.floor(x/10)===ul&&Math.floor((t+1)/10)===tl&&Math.floor((rval+1)/10)===rl);
 }
 const allNames=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("unique declaration names",new Set(allNames).size===allNames.length);
 const findings=[
 "The physical endpoint retains its complete OneTenZeroBoundaryProfile and complete existing ZeroBackFourNext result.",
 "The accepted P13 result already supplies exactly U2/T4 and U4/T9 alternatives at the following column, so no new U/T/R table is proved.",
 "The current T-back0 at that following column, together with original T-low2=1, derives the next-next room internally.",
 "Under following U2, the actual E growth and column equations give E+back+1=10*nextlow.",
 "The exact existing incoming scalar at its zero argument yields E9/back0; this is arithmetic reuse, not a fictitious admissible row.",
 "E9/back0 makes the next actual U at least9 by the unchanged growth identity.",
 "That next column has actual U-low0/U-back0/T-back0 from the complete P13 result.",
 "The exact accepted private physical_zero_low_nine_impossible and its scalar body exclude the U2 arm; all three helper dependencies match accepted P13 literally.",
 "The surviving following U4 has T9/R9/Q9, all original inner carries and outgoing low011/back100.",
 "The exact matched E transport with base3 and offset1 yields both E1/back0 and E10/back1, with matching next low.",
 "The new ports are 011/100, distinct from the old 111/000 frame, so no same-frame recurrence or unconditional return is claimed.",
 "The final theorem keeps the exact twenty original premises and calls the prior finite result once.",
 "The same n, same selected certificate, same full stop, and same strict/equality refinement are returned before the conditional new result.",
 "Selected equality, all earlier pair records, every old actual point and every E alias remain through the whole original stop.",
 "No A-base history, following Q cover or new actual-orbit premise is introduced.",
 "The full imported audit is independently expanded from both directions and every copied body is byte-bound.",
 "Only the two supplied P13 rows are evaluated; there is no assignment search or native execution.",
 "This complete generic module remains source-only, with the direct cd75 parent pending peer/native review."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:2,arguments:[14,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:2,host_status:"CLOUD_ONLY_NO_HOST_EXECUTION"};
}
