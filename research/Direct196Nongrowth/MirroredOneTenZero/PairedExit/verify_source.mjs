export function verifyOneTenZeroPaired(input) {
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
 ck("literal two imports",same(input.source.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen",
 "import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance"]));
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
 const unfolds=Object.keys(defs).map(n=>(n==="OneOneOneNineReturn"?
 "P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen.":
 n==="MirroredSelectedExit"||n==="MirroredThirdRow"?
 "P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.":module+".")+n);
 for(let k=0;k<3;k++){
  const d=c.declarations[k],ns=binders(d.arguments),found=declaration(input.source,d.name);
  ck("literal public source "+d.name,found.trimEnd()===("theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).trimEnd());
  ck("public argument order "+d.name,ns.join(" ")===d.call_arguments);
  ck("public argument count "+d.name,ns.length===[15,25,20][k]);
  const ea=expand(d.arguments,defs),eg=expand(d.goal,defs);
  ck("independent argument expansion "+d.name,expandRight(d.arguments,defs)===ea);
  ck("independent goal expansion "+d.name,expandRight(d.goal,defs)===eg);
  const example="example\n"+ea+" :\n"+eg+" := by\n  simpa only ["+unfolds.join(",")+"] using\n    ("+module+"."+d.name+" "+d.call_arguments+")\n";
  ck("complete full type "+d.name,c.type_examples[k]===example);
  ck("metadata type "+d.name,input.metadata.endpoints[k].type_example===example);
  ck("metadata declaration "+d.name,input.metadata.endpoints[k].name===module+"."+d.name);
  ck("audit complete application "+d.name,input.audit.includes("("+module+"."+d.name+" "+d.call_arguments+")"));
  ck("source axiom query "+d.name,input.source.includes("#print axioms "+d.name+"\n"));
  ck("audit axiom query "+d.name,input.audit.includes("#print axioms "+module+"."+d.name+"\n"));
 }
 const required=["back_equation","growth_identity","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases",
 "growth_lower_seven","lower_eight_from_seven","actual_three_equations","zero_cut_upper","zero_cut_nine_bit",
 "one_low_zero_back_tail","one_one_one_values","lower_eight_first_three","actual_one_one_one_zero_backs_lower_eight",
 "physical_eight_seventeen_one_one_one_nine","next_room_from_t_zero","exit_not_nine","shifted_pair_index","strictly_before","two_nine_columns_before_selected"];
 ck("complete required copy set",same(Object.keys(c.copied_helpers),required));
 for(const n of required){
  const origin=required.indexOf(n)<17?input.contexts.u14_r1:input.contexts.paired_r1;
  ck("literal supplier copy "+n,c.copied_helpers[n]===declaration(origin,n));
  ck("whole body in new source "+n,declaration(input.source,n)===c.copied_helpers[n]);
  ck("single declaration "+n,(input.source.match(new RegExp("^(?:private )?theorem "+n+"\\b","gm"))||[]).length===1);
 }
 for(const [n,raw] of Object.entries(c.definitions))ck("definition "+n,rawDef(input.source,n).trimEnd()===raw.trimEnd());
 ck("current U14 R1 pin",H.pin(input.contexts.u14_r1).sha256==="586de5b8e6a68a11164d6dc6e5f1f6a75ef655f8229ee75d6b51c7a4ff5cd99d");
 ck("paired R1 pin",H.pin(input.contexts.paired_r1).sha256==="b26ed88f6e74e797771b58c1bdaf33b33b26f0beb03860ab40862f05e59daae0");
 ck("accepted P13 pin",H.pin(input.contexts.p13).sha256==="24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25");
 ck("U14 import current pin",same(input.metadata.imports[0].source,H.pin(input.contexts.u14_r1)));
 ck("P13 import exact pin",same(input.metadata.imports[1].source,H.pin(input.contexts.p13)));
 ck("pending room explicit",input.metadata.transitive_pending[0].packet==="3599425065f6e3dd800906564569e9830c2bf404");
 ck("both historically missing helpers present",input.source.includes("private theorem zero_cut_upper ")&&input.source.includes("private theorem zero_cut_nine_bit "));
 ck("exact imported return definition",defs.OneOneOneNineReturn.trimEnd()===rawDef(input.contexts.u14_r1,"OneOneOneNineReturn").trimEnd());
 ck("exact selected certificate",defs.MirroredSelectedExit.trimEnd()===rawDef(input.contexts.paired_r1,"MirroredSelectedExit").trimEnd());
 ck("exact third-row definition",defs.MirroredThirdRow.trimEnd()===rawDef(input.contexts.paired_r1,"MirroredThirdRow").trimEnd());
 const p13=declaration(input.contexts.p13,"physical_low_zero_one_one_lower_two"),p13goal=p13.slice(p13.indexOf(" :\n")+3,p13.indexOf(" := by"));
 ck("entire accepted P13 result",c.definitions.ZeroBackFourNext.includes(p13goal.replace(/\bi\b/g,"(p+1)")));
 ck("P13 exact15 application",input.source.includes("ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two\n      u L (p+1) hu hNextL hU0 hT0 hR0\n      hUNext hUInner hTNext hTInner hRNext hRInner hLower"));

 const rows=input.rows,oldRows=input.old_rows,names=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
 ck("seven rows and six reused rows",rows.length===7&&oldRows.length===6);
 function rowsText(rs,vs){return rs.map(a=>"("+a.map((v,j)=>vs[j]+"="+v).join(" ∧ ")+")").join(" ∨\n  ");}
 ck("values exact",c.definitions.ZeroBackValues==="def ZeroBackValues (x t r q eta theta phi : Nat) : Prop :=\n  "+rowsText(rows.map(r=>r.slice(0,7)),names.slice(0,7))+"\n");
 ck("rows exact",c.definitions.ZeroBackRows==="def ZeroBackRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=\n  "+rowsText(rows,names)+"\n");
 ck("strict U0/U1/U4 exact",c.definitions.ZeroBackStrictDepartures==="def ZeroBackStrictDepartures (x t r q eta theta phi ul tl rl : Nat) : Prop :=\n  "+rowsText([rows[0],rows[4],rows[5]],names)+"\n");
 ck("equality Q10/Q11/Q14 exact",c.definitions.ZeroBackExitRows==="def ZeroBackExitRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=\n  "+rowsText([rows[1],rows[2],rows[3]],names)+"\n");
 for(let k=0;k<rows.length;k++){
  const [x,t,r,q,eta,theta,phi,ul,tl,rl]=rows[k],n="supplied row"+(k+1)+" ";
  ck(n+"U back0",Math.floor((x+eta)/10)===0);ck(n+"T emission",(x+1)%10+(x+eta)%10===t);
  ck(n+"T back0",Math.floor((t+theta)/10)===0);ck(n+"R emission",(t+1)%10+(t+theta)%10===r);
  ck(n+"R back0",Math.floor((r+phi)/10)===0);ck(n+"Q emission",(r+1)%10+(r+phi)%10===q);
  ck(n+"U output",Math.floor((x+1)/10)===ul);ck(n+"T output",Math.floor((t+1)/10)===tl);
  ck(n+"R output",Math.floor((r+1)/10)===rl);ck(n+"Q cover",[9,10,11,14].includes(q));
  if(k<6)ck(n+"literal shadow",same([x+10,t,r,q,eta,theta,phi],oldRows[k].slice(0,7)));
 }
 const scalar=declaration(input.source,"zero_back_values");
 ck("existing scalar call",scalar.includes("one_one_one_values (x+10) t r q eta theta phi"));
 ck("explicit shifted upper18",scalar.includes("have hShiftUpper : x+10≤18"));
 ck("explicit shifted back1",scalar.includes("have hShiftBack : 1=(x+10+eta)/10"));
 ck("both remainder identities",scalar.includes("hShiftLowMod")&&scalar.includes("hShiftBackMod"));
 ck("U9 separate existing prefix",scalar.includes("lower_eight_first_three x t r eta theta")&&scalar.includes("by_cases hNine : x=9"));
 ck("no fake admissible shadow",!scalar.includes("Admissible")&&!scalar.includes("fun "));
 const incoming=declaration(input.source,"one_ten_zero_incoming_values");
 ck("subtraction-free incoming",incoming.includes("value+beta+1=x+10*ell"));
 ck("U1 E0 retained",c.definitions.OneTenZeroIncomingValues.includes("x=1 ∧ value=0 ∧ beta=0 ∧ ell=0"));
 ck("U1 opposite E9 retained",c.definitions.OneTenZeroIncomingValues.includes("x=1 ∧ value=9 ∧ beta=1 ∧ ell=1 ∧ alpha=1 ∧ gamma=1"));
 ck("U0 opposite E9 retained",c.definitions.OneTenZeroIncomingValues.includes("x=0 ∧ value=9 ∧ beta=0 ∧ ell=1 ∧ alpha=1 ∧ gamma=0"));
 ck("base3 supplier reused",incoming.includes("incoming_a_base value alpha gamma beta ell 3"));
 ck("base8 supplier reused",incoming.includes("incoming_a_base value alpha gamma beta ell 8"));
 const pair=declaration(input.source,"physical_one_ten_zero_pair");
 ck("first U9 guard explicit",pair.includes("(hNine : u p=9)"));
 ck("first lower-eight supplier",pair.includes("actual_one_one_one_zero_backs_lower_eight\n    u L p"));
 ck("first E8/17 matched transport",pair.includes("matched_e_step e E p 1 8"));
 ck("second old physical prefix",pair.includes("physical_eight_seventeen_one_one_one_nine\n    e u E L (p+1)"));
 ck("two derived room steps",(pair.match(/next_room_from_t_zero/g)||[]).length===2);
 ck("second whole result",c.definitions.OneTenZeroPairProfile.includes("OneOneOneNineReturn e u E L (p+1)"));
 ck("explicit SAME next frame",c.definitions.OneTenZeroPairProfile.includes("OneTenZeroFrame e u E L (p+2)"));
 const four=declaration(input.source,"physical_one_ten_zero_four_next");
 ck("U4 E3/12 derived",four.includes("matched_e_step e E p 1 3"));
 ck("U4 lower2 derived",four.includes("three_frame_lower_two (u (p+1))"));
 ck("U4 room derived",four.includes("next_room_from_t_zero T E L p"));
 const finite=c.declarations[2];
 ck("selected-minus-current rank",finite.proof.includes("∀ d b, selected-b=d →"));
 ck("rank drops exactly two",finite.proof.includes("selected_distance_drops selected b d hSize hNextBefore"));
 ck("Core recursor and constructor",finite.proof.includes("induction d using Nat.strongRecOn with\n    | ind d ih =>"));
 ck("no public U9 or non9 premise",!finite.arguments.includes("u p=9")&&!finite.arguments.includes("u p≠9"));
 ck("full original selected certificate first",finite.goal.startsWith("    MirroredSelectedExit u L start selected ∧"));
 ck("ordered whole pair records",c.definitions.OneTenZeroPairedStop.includes("∀ r, r<n → OneTenZeroPairRecord"));
 ck("every earlier point",c.definitions.OneTenZeroPairedStop.includes("∀ j, p≤j → j<stop → ZeroBackNinePoint"));
 ck("both terminal positions",c.definitions.OneTenZeroPairedStop.includes("stop<selected ∧")&&c.definitions.OneTenZeroPairedStop.includes("stop=selected ∧"));
 ck("first non9 literal",c.definitions.OneTenZeroPairedStop.includes("u stop≠9"));
 ck("whole physical terminal retained",c.definitions.OneTenZeroPairedStop.includes("OneTenZeroBoundaryProfile e u E L stop"));
 ck("conditional U4 next margin",c.definitions.OneTenZeroPairedStop.includes("u stop=4 → stop+1<selected"));
 ck("finite public proof omega-free",!/\bomega\b/.test(finite.proof));
 ck("two actual Q9 columns supply rank room",finite.proof.includes("two_nine_columns_before_selected"));
 ck("no A-base public history",c.declarations.every(d=>!/\b(A|a|base)\b/.test(d.arguments)));
 ck("bounded overlap record",input.scope.issue505.comment_count===146&&input.scope.issue505.only_exact_frame_owner===8076037049);
 const allNames=[...input.source.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("unique theorem names",new Set(allNames).size===allNames.length);
 ck("every new predicate unfolded in audit",Object.keys(c.definitions).every(n=>input.audit.includes(module+"."+n)));
 const findings=[
 "The current frame is actual low111/back000 with previous E1 or E10 and matched E carries.",
 "Six non-nine rows reuse the exact current R1 scalar after x+10; no admissible shadow row is asserted.",
 "The U9 boundary reuses the existing lower-eight prefix and retains inner000 and next111.",
 "All seven actual rows and all three selected-equality rows remain.",
 "The incoming balance remains subtraction-free before zero and one cases are split.",
 "U0 retains E9/back0/low1 with previous back1 and inner back0.",
 "U1 retains E0/back0/low0 and E9/back1/low1 with the required previous and inner bits.",
 "U4 retains E3/12; U9 retains E8/17.",
 "Each pair uses the actual first U9 guard; the finite theorem derives the first failed guard rather than assuming repeated guards.",
 "The second U9 follows from the exact copied E8/17 physical prefix.",
 "The pair returns the whole first frame and the complete existing second-column result.",
 "Both room steps use actual T-back0 and the explicit original T-low2=1.",
 "The SAME-selected distance decreases strictly by two.",
 "All prior pairs are ordered, with a complete actual point at every prior column.",
 "The original selected certificate, six cuts, and Q-nine prefix remain unchanged.",
 "Strict departures retain U0/U1/U4; equality retains Q10/Q11/Q14.",
 "U4's following lower2 follows from the SAME E3/12 growth equation.",
 "The accepted P13 public theorem is reused with all fifteen arguments and its whole result.",
 "U4 gives a strict following-column margin, not a fixed exit distance.",
 "No A-base descent, orbit occurrence, unconditional recurrence, or 010/101 identification is asserted.",
 "U14 and paired-room suppliers remain pending source dependencies; P13 is bound to Root's original acceptance record.",
 "This is source/data verification in Functions JavaScript, not Lean compilation or kernel acceptance."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-static-source-review-v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_ONLY",
 module,checks,checks_count:checks.length,failed,findings,findings_count:findings.length,
 source:H.pin(input.source),audit:H.pin(input.audit),full_endpoints:3,arguments:[15,25,20],
 native_executions:0,scalar_assignment_searches:0,supplied_rows_checked:7,host_status:"OFFLINE_CLOUD_ONLY"};
}
