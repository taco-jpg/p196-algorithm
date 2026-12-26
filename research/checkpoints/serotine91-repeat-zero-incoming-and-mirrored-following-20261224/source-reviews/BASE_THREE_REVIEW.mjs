"use strict";
/* Independent static/API review of the exact source-only base-three packet.
   Run: reviewBaseThree(JSON.parse(inputsRaw), H), where H.pin implements
   UTF-8 bytes, SHA256, and Git blob SHA1. No Lean, host, network, or scalar search. */
function reviewBaseThree(I,H) {
  const checks=[],findings=[];
  function C(name,pass,detail) {
    checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
    if(!pass) throw Error("Independent check failed: "+name);
  }
  const samePin=(raw,p)=>{const v=H.pin(raw);return ["bytes","sha256","git_blob"].every(k=>v[k]===p[k]);};
  const normalize=s=>s.replace(/\s+/g," ").trim();
  function declaration(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=s.match(re);
    if(!m)throw Error("Missing declaration "+name);
    const from=m.index,tail=s.slice(from);
    const next=tail.slice(1).search(/^(?:(?:private )?(?:theorem|def) |end |#print )/m);
    return (next<0?tail:tail.slice(0,next+1)).trimEnd()+"\n";
  }
  function definitionBody(s,name) {
    const d=declaration(s,name),at=d.indexOf(": Prop :=\n");
    if(at<0)throw Error("Missing Prop body "+name);
    return d.slice(at+": Prop :=\n".length).trimEnd().replace(/^    /,"");
  }
  function binders(head) {
    let depth=0,start=-1;const out=[];
    for(let i=0;i<head.length;i++){
      if(head[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(head[i]===")"){depth--;if(depth===0&&start>=0){
        const t=head.slice(start,i),j=t.indexOf(":");
        if(j<0)throw Error("Untyped binder");
        for(const name of t.slice(0,j).trim().split(/\s+/))out.push({name,type:t.slice(j+1).trim()});
      }}
    }
    if(depth)throw Error("Unbalanced header");
    return out;
  }
  const rows=[
    {u:9,e:10,eb:1,el:1,base:7},
    {u:12,e:4,eb:0,el:0,base:1},
    {u:12,e:13,eb:1,el:1,a:9,back:1,low:0,alpha:0,inner:1},
    {u:13,e:5,eb:0,el:0,base:2},
    {u:14,e:6,eb:0,el:0,base:3}
  ];
  for(const [field,expected] of [
    ["target_packet_raw",I.expected.target],
    ["baseline_packet_raw",I.expected.baseline],
    ["baseline_independent_review_raw",I.expected.baseline_review],
    ["point_packet_raw",I.expected.point]
  ])C("immutable raw input: "+field,samePin(I[field],expected),expected);
  const p=JSON.parse(I.target_packet_raw),b=JSON.parse(I.baseline_packet_raw),
    point=JSON.parse(I.point_packet_raw),prior=JSON.parse(I.baseline_independent_review_raw);
  C("target packet has exactly fourteen files",Object.keys(p.files).length===14);
  for(const [path,f] of Object.entries(p.files))C("complete target file pin: "+path,samePin(f.content,f),H.pin(f.content));
  const source=p.files["ElevenFiveFourMirroredBaseThreeIncoming.lean.txt"].content,
    audit=p.files["ImportedAudit.lean.txt"].content,
    baseSource=b.files["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"].content,
    baseAudit=b.files["ImportedAudit.lean.txt"].content,
    pointSource=point.files["ElevenFiveFourMirroredEightOneIncoming.lean.txt"].content,
    pointAudit=point.files["ImportedAudit.lean.txt"].content;
  C("frozen target source identity",samePin(source,I.expected.source));
  C("frozen target full audit identity",samePin(audit,I.expected.audit));
  C("target top-level source pin",samePin(source,p.source));
  C("target top-level audit pin",samePin(audit,p.audit));
  C("baseline source exact to its packet",samePin(baseSource,b.files["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"]));
  C("baseline full audit exact to its packet",samePin(baseAudit,b.files["ImportedAudit.lean.txt"]));
  C("retained baseline review binds source",samePin(baseSource,prior.source));
  C("retained baseline review binds audit",samePin(baseAudit,prior.audit));
  C("baseline review is independent and all checks passed",prior.all_checks_pass===true&&prior.source_corrections_requested.length===0);
  C("current point source exact to its packet",samePin(pointSource,point.files["ElevenFiveFourMirroredEightOneIncoming.lean.txt"]));
  C("current point audit exact to its packet",samePin(pointAudit,point.files["ImportedAudit.lean.txt"]));
  const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming",
    endpoint="physical_base_three_incoming_rows";
  C("exact target module",p.module===module&&source.includes("namespace "+module+"\n"));
  C("single public endpoint",(source.match(/^theorem /gm)||[]).length===1);
  C("literal import is the existing current-Q9 point module",
    (source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming");
  C("no proof admissions or kernel bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(source+"\n"+audit));
  C("no source native command",(source.match(/^#/gm)||[]).length===1&&source.includes("#print axioms "+module+"."+endpoint));
  for(const s of ["set_option autoImplicit false","set_option Elab.async false",
    "set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
    C("same source/audit setting: "+s,source.includes(s)&&audit.includes(s)&&baseSource.includes(s));
  const d=p.files["public/"+endpoint+".lean.txt"].content,
    proof=p.files["proofs/"+endpoint+".lean.txt"].content,
    full=declaration(source,endpoint);
  C("literal public declaration and proof file assemble source",full===d+proof);
  const head=d.slice(0,d.indexOf("\n    let p :=")),
    goal=d.slice(head.length+1,-" := by\n".length);
  C("full declaration ends with by",d.endsWith(" := by\n"));
  const bd=b.files["public/physical_base_two_incoming_rows.lean.txt"].content,
    bh=bd.slice(0,bd.indexOf("\n    let p :="));
  const expectedHead=bh.replace("physical_base_two_incoming_rows",endpoint)
    .replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=3+9*carry a (A-k))");
  C("whole header changes only endpoint and fixed A base",head===expectedHead);
  const args=binders(head),oldArgs=binders(bh);
  C("exact thirty-one explicit arguments",args.length===31&&oldArgs.length===31);
  for(let i=0;i<args.length;i++){
    const expectedType=oldArgs[i].name==="hAPrevious"?
      oldArgs[i].type.replace("a k=2+9*carry a (A-k)","a k=3+9*carry a (A-k)"):oldArgs[i].type;
    C("complete argument "+(i+1)+": "+args[i].name,
      args[i].name===oldArgs[i].name&&args[i].type===expectedType,args[i]);
  }
  C("one-column room remains the only local room premise",args.find(x=>x.name==="hRoom").type==="k+1<A");
  C("both previous E modes and matching actual carry are retained",
    args.find(x=>x.name==="hEPrevious").type==="e k=8+9*carry e (E-k)"&&
    args.find(x=>x.name==="hELow").type==="carry e (k+1)=carry e (E-k)");
  C("current Q9 remains actual three-successor premise",
    args.find(x=>x.name==="hQ9").type==="nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9");
  C("no public current U9 or successor guard added",!args.some(x=>/^hUNine/.test(x.name))&&!head.includes("u (k+1)=9"));
  const alpha="carry a (A-k)",delta="carry a (A-(p+1))",beta="carry a (A-p)",low="carry a (p+1)";
  for(const [name,value] of [["p","k+1"],["alpha",alpha],["delta",delta],["beta",beta],["low",low]])
    C("actual conclusion alias "+name,goal.includes("let "+name+" := "+value+"\n"));
  const copied=JSON.parse(p.files["COPIED_HELPERS.json"].content);
  const expectedHelpers=["back_equation","growth_identity","shifted_balance","incoming_column_balance","regular_incoming_data","regular_e_bounds","incoming_a_base"];
  C("exact seven reused helper names",JSON.stringify(Object.keys(copied))===JSON.stringify(expectedHelpers));
  for(const name of expectedHelpers){
    const raw=copied[name];
    C("literal helper retained in baseline: "+name,baseSource.includes(raw)&&declaration(baseSource,name)===raw);
    C("literal helper retained in target: "+name,source.includes(raw)&&declaration(source,name)===raw);
  }
  const authority=JSON.parse(p.files["AUTHORITY.json"].content);
  C("source context is byte-exact reviewed baseline",p.files["context/BASE_TWO_SOURCE.lean.txt"].content===baseSource);
  C("authority baseline packet is genuine held identity",JSON.stringify(authority.base_two_packet)===JSON.stringify({git_blob:I.expected.baseline.git_blob,bytes:I.expected.baseline.bytes,sha256:I.expected.baseline.sha256}));
  C("authority source hash is exact",samePin(baseSource,authority.base_two_source));
  C("authority point and independent review identities",authority.point_packet===I.expected.point.git_blob&&authority.source_review===I.expected.baseline_review.git_blob);
  const baseBuilt=JSON.parse(p.files["context/BASE_TWO_BUILT.json"].content);
  C("retained baseline construction source/audit exact",baseBuilt.source===baseSource&&baseBuilt.audit===baseAudit);
  C("retained baseline construction declaration/proof exact",baseBuilt.declaration===bd&&baseBuilt.proof===b.files["proofs/physical_base_two_incoming_rows.lean.txt"].content);
  for(const name of expectedHelpers)C("construction helper identical: "+name,baseBuilt.copiedHelpers[name]===copied[name]);

  const epc=JSON.parse(point.files["CONSTRUCTION.json"].content),pointEndpoint=epc.endpoints[0];
  C("point endpoint exact exported name",pointEndpoint.name==="actual_reflected_mirrored_nine_rows");
  C("point source has full fifteen-argument declaration",binders(pointEndpoint.arguments).length===15&&
    pointSource.includes("theorem "+pointEndpoint.name+"\n"+pointEndpoint.arguments+" :\n"+pointEndpoint.goal+" := by\n"+pointEndpoint.proof));
  const pointExpansion=p.files["POINT_AUDIT.txt"].content.trimEnd();
  C("complete point expansion identical to held dependency audit",
    "    ("+pointExpansion+")"===pointEndpoint.expanded_goal&&pointAudit.includes(pointEndpoint.expanded_goal));
  const pointCall="u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9";
  C("actual supplier receives all fifteen arguments unchanged",
    proof.includes("have hRows := ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows\n    "+pointCall));
  C("point call differs only by the derived interior proof name",
    pointCall===pointEndpoint.apply.replace(" hp "," hpL "));
  C("room derives p<E and p<L internally",proof.includes("have hpE : p<E := by dsimp [p]; omega")&&proof.includes("have hpL : p<L := by omega"));
  C("point full conclusion retained in output",goal.includes("MirroredInletFourRows u L p ∧")&&proof.includes("exact ⟨hRows,"));
  const oldProof=b.files["proofs/physical_base_two_incoming_rows.lean.txt"].content;
  const proofRecipe=[
    ["regular_incoming_data a e A E k 2","regular_incoming_data a e A E k 3"],
    ["(carry a (A-p)) (carry a (p+1)) (e p) 2","(carry a (A-p)) (carry a (p+1)) (e p) 3"],
    ["have hELower : 1≤e p","have hELower : 2≤e p"],
    ["have hEUpper : e p≤12","have hEUpper : e p≤13"],
    ["base_two_e_cases","base_three_e_cases"],
    ["base_two_complete_cases","base_three_complete_cases"]
  ];
  let changed=oldProof;
  for(const [before,after] of proofRecipe){
    C("public proof substitution is unique: "+before,changed.split(before).length===2);
    changed=changed.replace(before,after);
  }
  C("entire public proof differs only by six base/name substitutions",changed===proof);
  let reversed=proof;
  for(const [before,after] of proofRecipe.slice().reverse())reversed=reversed.replace(after,before);
  C("whole public proof inverse is exact",reversed===oldProof);
  C("A-data retains exact actual bounds/equations",
    proof.includes("obtain ⟨hA,hAlpha,hDelta,hBeta,hABack,hANext,hABalance⟩ := hAData"));
  C("E-data retains exact actual bounds/equations",
    proof.includes("obtain ⟨hE,hEAlpha,hEDelta,hEBackBound,hEBack,hENext,hEBalance⟩ := hEData"));
  C("A applies existing regular data at base three",
    proof.includes("regular_incoming_data a e A E k 3 ha hEA hag hae\n    hRoom hAPrevious hALow"));
  C("E applies existing regular data at base eight",
    proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu\n    hpE hEPrevious hELow"));
  C("range uses the A quotient and actual back bound",
    proof.includes("hAlpha hBeta hANext hABalance")&&proof.includes("have hELower : 2≤e p")&&proof.includes("have hEUpper : e p≤13 := hRange.2"));
  C("physical E classifier uses all actual quotient and balance facts",
    proof.includes("hELower hEUpper hEAlpha hEDelta hEBack hENext hEBalance hUCover"));
  C("physical A classifier uses same actual predecessor/inner carries",
    proof.includes("hA hAlpha hDelta hABack hANext hABalance hECases"));
  const retained=[
    "alpha≤1 ∧ delta≤1 ∧ beta≤1",
    "carry e (E-k)≤1 ∧ carry e (E-(p+1))≤1",
    "2≤e p ∧ e p≤13",
    "a p+beta+3=e p+10*low",
    "e p+carry e (E-p)+8=u p+10*carry e (p+1)",
    "BaseThreeIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low"
  ];
  for(const x of retained)C("complete retained conclusion: "+normalize(x),goal.includes(x));
  const eCases=definitionBody(source,"BaseThreeECases"),cases=definitionBody(source,"BaseThreeIncomingCases");
  const expectedE=rows.map(r=>"(u="+r.u+" ∧ e="+r.e+" ∧ back="+r.eb+" ∧ low="+r.el+")").join(" ∨\n    ");
  const expectedCases=rows.map(r=>r.base!==undefined?
    "(u="+r.u+" ∧ e="+r.e+" ∧ eb="+r.eb+" ∧ el="+r.el+" ∧ a="+r.base+"+9*back ∧ low=back)":
    "(u=12 ∧ e=13 ∧ eb=1 ∧ el=1 ∧\n      a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1)").join(" ∨\n    ");
  C("E predicate is exactly the five correlated rows",eCases===expectedE);
  C("A/E predicate is exactly the four regular plus opposite-nine families",cases===expectedCases);
  C("new source has exactly three private scalar theorems",
    (source.match(/^private theorem base_three_/gm)||[]).length===3);
  const escalar=declaration(source,"base_three_e_cases"),
    boundary=declaration(source,"base_three_thirteen_boundary"),
    complete=declaration(source,"base_three_complete_cases");
  for(const [text,label] of [
    ["(hLower : 2≤e) (hUpper : e≤13)","derived E interval"],
    ["(hAlpha : alpha≤1) (hInner : inner≤1)","actual binary carries"],
    ["(hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)","actual E quotients"],
    ["(hBalance : e+back+8=u+10*low)","subtraction-free E balance"],
    ["(hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14)","complete point cover"]
  ])C("E scalar premise: "+label,escalar.includes(text));
  C("E scalar splits only <=8,9,>=10",escalar.includes("by_cases hSmall : e≤8")&&escalar.includes("by_cases hNine : e=9"));
  C("E scalar explicitly establishes both quotient bits in each interval",
    escalar.includes("have hb : back=0 := by omega")&&escalar.includes("have hl : low=0 := by omega")&&
    escalar.includes("have hb : back=1 := by omega")&&escalar.includes("have hl : low=1 := by omega"));
  C("E nine wrap remains separately excluded",escalar.includes("have hb : back≤1 := by omega")&&escalar.includes("have hl : low≤1 := by omega")&&escalar.includes("rcases hCover with h9 | h12 | h13 | h14 <;> omega"));
  C("opposite-nine helper takes <=18 and both binary bounds",
    boundary.includes("(ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)"));
  C("opposite-nine helper uses actual back/low equations",
    boundary.includes("(hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)"));
  C("opposite-nine helper exact offset10 equation",
    boundary.includes("(hBalance : a+back+3=13+10*low)"));
  C("opposite-nine helper retains all five correlations",
    boundary.includes("a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1 := by"));
  C("opposite-nine helper splits <=8,9,>=10",
    boundary.includes("by_cases hSmall : a≤8")&&boundary.includes("by_cases hNine : a=9"));
  C("E13 helper is applied with same complete actual data",
    complete.includes("base_three_thirteen_boundary a alpha inner back low\n      ha hAlpha hInner hBack hLow hBal"));
  for(const r of rows.filter(r=>r.base!==undefined))
    C("regular row reuses full A helper at offset "+r.base,
      complete.includes("incoming_a_base a alpha inner back low "+r.base+"\n      ha hAlpha hInner (by decide) (by decide) hBack hLow hBal"));
  C("full case constructor order is ten/four/thirteen/five/six",
    complete.includes("rcases hCases with h10 | h4 | h13 | h5 | h6"));
  C("incorrect A18 never enters executable family",
    !cases.includes("a=18")&&!boundary.includes("a=18"));
  const fullCaseMap={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",
    el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
  const fullCases=cases.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,x=>fullCaseMap[x]);
  const caseApplication="BaseThreeIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low";
  C("audit predicate substitution sites unique",goal.split("MirroredInletFourRows u L p").length===2&&goal.split(caseApplication).length===2);
  const expanded=goal.replace("MirroredInletFourRows u L p","("+pointExpansion+")").replace(caseApplication,"("+fullCases+")");
  const auditHeader="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const call=args.map(x=>x.name).join(" ");
  const reconstructedAudit=auditHeader+head.replace("theorem "+endpoint,"example")+"\n"+expanded+" := by\n  simpa only [MirroredInletFourRows, "+module+".BaseThreeIncomingCases] using\n    ("+module+"."+endpoint+" "+call+")\n\n#print axioms "+module+"."+endpoint+"\n";
  C("independent full expanded audit reconstruction exact",reconstructedAudit===audit);
  C("audit has exactly one complete example",(audit.match(/^example\b/gm)||[]).length===1);
  C("full example contains neither abbreviated output predicate",
    !expanded.includes("MirroredInletFourRows")&&!expanded.includes("BaseThreeIncomingCases"));
  C("complete original point fields survive audit",expanded.includes("("+pointExpansion+")"));
  C("all five incoming families survive audit",expanded.includes("("+fullCases+")"));
  C("audit applies thirty-one original arguments once",audit.includes("("+module+"."+endpoint+" "+call+")"));
  C("source and audit query same single endpoint",
    (audit.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+module+"."+endpoint&&
    (source.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+module+"."+endpoint);

  for(const r of rows){
    C("supplied E row balance U"+r.u+"/E"+r.e,r.e+r.eb+8===r.u+10*r.el);
    C("supplied E row actual quotient range U"+r.u+"/E"+r.e,
      Math.floor(r.e/10)===r.eb&&Math.floor((r.e+1)/10)===r.eb&&r.el===r.eb);
    if(r.base!==undefined){
      C("regular A offset E"+r.e,r.base+3===r.e&&1<=r.base&&r.base<=8);
      C("regular A quotient intervals E"+r.e,
        r.base+1<10&&r.base+9>=10&&r.base+10<20&&r.base+9<=18);
    }else{
      C("opposite A9 actual quotients",Math.floor((r.a+r.inner)/10)===r.back&&Math.floor((r.a+r.alpha)/10)===r.low);
      C("opposite A9 exact shifted balance",r.a+r.back+3===r.e+10*r.low);
    }
  }
  C("E-nine wrap incompatible with all four allowed U values",17>14&&8<9);
  C("A-small offset10 would require a=10 outside <=8",13-3===10&&10>8);
  C("A-large offset10 would require a=19 outside <=18",13+10-3-1===19&&19>18);
  C("base-three interval is exactly base-minus-one to base-plus-ten",3-1===2&&3+10===13);
  const correction=p.files["CORRECTED_PRELIMINARY_ARGUMENT.md"].content;
  C("incorrect preliminary A18 claim retained as corrected history",
    correction.includes("Before source construction")&&correction.includes("A18")&&correction.includes("a+back=10+10*low")&&correction.includes("incorrect branch never entered"));
  C("source status does not claim native or recurrence",
    p.files["PROOF.md"].content.includes("source construction and author checks only")&&
    p.files["PROOF.md"].content.includes("No recurrence")&&authority.native===0);
  const builder=eval(p.files["build_source.mjs"].content+"\n;buildBaseThreeIncoming");
  const rebuilt=builder(baseBuilt,pointExpansion);
  C("author generator reproduces full source byte-for-byte",rebuilt.source===source);
  C("author generator reproduces full audit byte-for-byte",rebuilt.audit===audit);
  C("author generator declaration/proof match independent extraction",rebuilt.declaration===d&&rebuilt.proof===proof);
  C("author generator expanded goal matches independent expansion",rebuilt.fullGoal===expanded);
  C("author generator copies no changed helper",expectedHelpers.every(n=>rebuilt.copiedHelpers[n]===copied[n]));
  findings.push(
    {id:"M01",claim:"The entire thirty-one-argument actual interface is inherited from reviewed base2, with only the fixed preceding A coefficient base changing from2 to3. The SAME a/e/u functions, widths, two growth clocks, three nongrowth clocks and current Q9 remain explicit.",evidence:"Exact public-header comparison and per-argument parsing."},
    {id:"M02",claim:"The local position is p=k+1. k+1<A and E=A+1, L=E+1 establish p<E and p<L internally; no second-column or future exit room is asserted.",evidence:"Literal public proof and arithmetic width implications."},
    {id:"M03",claim:"Both preceding E8 and E17 modes are retained through e k=8+9*carry e(E-k), with the SAME lowcarry equal to that reflected carry.",evidence:"Unchanged hEPrevious/hELow and exact base8 regular-data specialization."},
    {id:"M04",claim:"The existing fifteen-argument actual current-Q9 point is applied with every original clock, low/reflected cut and admissibility premise. Its full four correlated U/T/R rows are retained, not just the U cover.",evidence:"Held point source/audit and literal complete application."},
    {id:"M05",claim:"Actual A growth and its column equation give a_p+beta+3=e_p+10*low. The prior A carry cancels through the matched preceding A=3+9*alpha and low=alpha fields.",evidence:"Seven literal helper copies, exact incoming_column_balance and shifted_balance."},
    {id:"M06",claim:"The A quotient/remainder identity gives 2<=e_p<=13. It does not depend on assuming U9, assigning free carries, or discarding the E17 predecessor.",evidence:"Existing regular_e_bounds with base3, actual alpha<=1 and beta<=1."},
    {id:"M07",claim:"For e<=8 both E quotient carries are zero, so the E balance gives u=e+8. The lower bound excludes U9/E1, leaving U12/E4, U13/E5 and U14/E6.",evidence:"The first explicit branch of base_three_e_cases and three supplied row balances."},
    {id:"M08",claim:"At e=9 the balance would put u in7..8 when the outgoing low carry is1, or17..18 when it is0; neither interval intersects the retained cover9/12/13/14.",evidence:"Separate e=9 branch, binary quotient bounds, interval arithmetic."},
    {id:"M09",claim:"For10<=e<=13 both E quotient carries are1, giving u=e-1. Exactly U9/E10 and U12/E13 remain; E14 and E15 are excluded by the actual upper bound.",evidence:"The final explicit E branch and actual two quotient identities."},
    {id:"M10",claim:"The regular E10, E4, E5 and E6 branches produce offsets7,1,2,3 respectively. The exact reused incoming_a_base theorem returns a=offset+9*back and nextlow=back for each branch.",evidence:"All four complete helper applications and literal regular predicates."},
    {id:"M11",claim:"The E13 branch has offset10: a+back=10+10*low. At a<=8 both quotient carries vanish, requiring a=10. At a>=10 both equal1, requiring a=19. Both contradict the retained coefficient range.",evidence:"Explicit three-interval proof in base_three_thirteen_boundary; no assignment search."},
    {id:"M12",claim:"The surviving E13 boundary is exactly a=9, reflected back=1, nextlow=0, preceding A back=0 and inner A back=1. Every correlation is returned in source and full audit.",evidence:"Exact quotient equations, five-field boundary result, literal audit expansion."},
    {id:"M13",claim:"A18 is not a base3 E13 branch. The author's incorrect preliminary proposal is preserved as a corrected historical note and is absent from executable source families and audit.",evidence:"CORRECTED_PRELIMINARY_ARGUMENT.md and exact predicate comparison."},
    {id:"M14",claim:"All carry parameters in the public result are actual carries of the retained SAME functions at their original widths. The small arithmetic lemmas are used only after actual carry bounds and equations are derived.",evidence:"Five conclusion let-bindings and exact hAData/hEData projections."},
    {id:"M15",claim:"The source returns both shifted balances, all five original carry bounds, the E interval, the full point profile and all five incoming alternatives.",evidence:"Independent conjunction inventory and final complete tuple."},
    {id:"M16",claim:"The copied helpers are literal declaration bodies from the held independently reviewed base2 source. The complete public proof changes only six documented base/name substitutions and reverses exactly.",evidence:"Seven helper comparisons and full proof forward/inverse reconstruction."},
    {id:"M17",claim:"The existing point proof is reused without arithmetic reproof, and all seven baseline helpers retain their original statements and proof bodies.",evidence:"Literal dependency application and declaration identities."},
    {id:"M18",claim:"The imported audit is a complete single example with all31 explicit inputs, the full four-row point expansion, all carry/balance fields, and all five fully expanded A/E cases.",evidence:"Independent exact audit reconstruction, not merely the author's generator."},
    {id:"M19",claim:"The standalone author generator independently reproduces both frozen source and audit when given the exact held baseline construction and point expansion.",evidence:"Executed JavaScript reproduction after independent source/API checks."},
    {id:"M20",claim:"This is a necessary actual-row classification. It adds no current U9 guarantee, successor Q9 assumption, recurrence, global realization or occurrence in the 196 orbit.",evidence:"Complete public hypotheses and conclusion, stated source-only scope."},
    {id:"M21",claim:"Five supplied E-row balances and four symbolic regular quotient intervals plus the single opposite-A9 tuple were checked as supplementary arithmetic. No free-bit assignment enumeration or orbit search was performed.",evidence:"Explicit fixed rows in the review program; no generated assignment space."},
    {id:"M22",claim:"No source correction is requested after complete static/API/mathematical inspection. Native compilation, kernel replay and the imported audit remain unexecuted for this target in this review.",evidence:"The reviewed bytes are unchanged; execution log records JavaScript only."}
  );
  return {
    schema:"p196-independent-base-three-source-review-v1",
    status:"PASS_INDEPENDENT_FULL1_SOURCE_API_MATH_NATIVE_PENDING",
    reviewer:"/root/direct196_frontier",source_author:"/root",
    packet:I.expected.target,module,endpoints:[module+"."+endpoint],
    source:H.pin(source),audit:H.pin(audit),
    public_argument_count:args.length,public_argument_names:args.map(x=>x.name),
    public_full_type:d,public_proof:proof,full_expanded_example:reconstructedAudit,
    retained_conclusion_fields:retained,
    copied_helpers:expectedHelpers.map(name=>({name,pin:H.pin(copied[name]),baseline_same:true,target_same:true})),
    exact_public_proof_substitutions:proofRecipe,
    incoming_rows:rows,
    new_private_statements:{
      e_classifier:escalar.slice(0,escalar.indexOf(" := by")),
      opposite_nine_boundary:boundary.slice(0,boundary.indexOf(" := by")),
      whole_case_combiner:complete.slice(0,complete.indexOf(" := by"))
    },
    contexts:{baseline:I.expected.baseline,baseline_review:I.expected.baseline_review,
      point:I.expected.point,point_source:H.pin(pointSource),point_audit:H.pin(pointAudit),
      point_review_locator:I.provenance.point_source_review},
    file_pins:Object.fromEntries(Object.entries(p.files).map(([name,f])=>[name,H.pin(f.content)])),
    check_count:checks.length,checks,all_checks_pass:checks.every(c=>c.pass),
    finding_count:findings.length,findings,
    source_corrections_requested:[],
    execution:{javascript_review:"executed",author_generator_reconstruction:"executed",
      native_compiles:0,kernel_replays:0,lean_audits:0,host_probes:0,
      provider_original_acquisitions:0,scalar_assignment_searches:0},
    limitations:[
      "Independent source/API/mathematical review is not native acceptance.",
      "The current target and its imported current-Q9 point remain native-pending in this review.",
      "The point's independent review locator was supplied in prior custody; its raw report was not reacquired here.",
      "No first-U9 guarantee, unguarded recurrence, global realization or orbit occurrence follows."
    ]
  };
}
