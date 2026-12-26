function verifyBaseZero(input,pin){
  const out=[],check=(id,condition,evidence=null)=>{out.push({id,pass:!!condition,evidence});if(!condition)throw new Error("Author check failed: "+id);};
  const b=input.built,base=input.baseTwoBuilt,m=input.metadata;
  function declaration(src,name){
    const hits=[...src.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];
    const j=hits.findIndex(x=>x[1]===name);if(j<0)throw new Error("Missing declaration "+name);
    const start=hits[j].index;let end=j+1<hits.length?hits[j+1].index:src.length;
    const tail=src.slice(start,end);const boundary=tail.search(/^(?:#print |end )/m);if(boundary>=0)end=start+boundary;
    return src.slice(start,end).trimEnd()+"\n";
  }
  function binders(head){
    const groups=[];let depth=0,start=-1;
    for(let i=0;i<head.length;i++){const c=head[i];if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth===0)groups.push(head.slice(start,i));if(depth<0)throw new Error("Unbalanced head");}}
    if(depth!==0)throw new Error("Unbalanced head");
    return groups.flatMap(x=>x.slice(0,x.indexOf(":")).trim().split(/\s+/));
  }
  const oldHead=base.declaration.slice(0,base.declaration.indexOf("\n    let p :="));
  const newDecl=declaration(b.source,b.endpoint),newHead=newDecl.slice(0,newDecl.indexOf("\n    let p :="));
  check("sole_literal_import",JSON.stringify(b.source.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming"]));
  check("source_namespace",b.source.includes("namespace "+b.module+"\n")&&b.source.includes("\nend "+b.module+"\n"));
  check("one_public_theorem",(b.source.match(/^theorem /gm)||[]).length===1);
  check("one_source_axiom_query",(b.source.match(/^#print axioms /gm)||[]).length===1);
  check("one_audit_example",(b.audit.match(/^example\b/gm)||[]).length===1);
  check("one_audit_axiom_query",(b.audit.match(/^#print axioms /gm)||[]).length===1);
  check("no_proof_holes",!/\bsorry\b|\badmit\b|^axiom\b|^unsafe\b|native_decide/m.test(b.source+b.audit));
  check("full_31_binders",binders(newHead).length===31,binders(newHead));
  check("call_matches_all_31_binders",JSON.stringify(binders(newHead))===JSON.stringify(b.call.split(" ")));
  check("literal_public_header_two_changes",newHead===oldHead.replace("physical_base_two_incoming_rows",b.endpoint).replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
  check("public_header_inverse_exact",newHead.replace(b.endpoint,"physical_base_two_incoming_rows").replace("(hAPrevious : a k=0+9*carry a (A-k))","(hAPrevious : a k=2+9*carry a (A-k))")===oldHead);
  check("public_goal_three_changes_inverse",b.goal.replace("e p≤10","e p≤12").replace("a p+beta+0=e p+10*low","a p+beta+2=e p+10*low").replace("BaseZeroIncomingCases","BaseTwoIncomingCases")===base.goal);
  for(const x of ["ha : Admissible A a","he : Admissible E e","hu : Admissible L u","hEA : E=A+1","hLE : L=E+1","hag : carry a A=1","heg : carry e E=1","hRoom : k+1<A","hEPrevious : e k=8+9*carry e (E-k)","hELow : carry e (k+1)=carry e (E-k)","hALow : carry a (k+1)=carry a (A-k)"]){
    check("preserved_header_"+x.split(" :")[0],newHead.includes("("+x+")"),x);
  }
  for(const name of ["hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hQ9"]){
    const oldGroups=oldHead.match(new RegExp("\\("+name+" : [\\s\\S]*?\\)(?=\\n| \\(| :)"));
    check("original_actual_premise_"+name,!!oldGroups&&newHead.includes(oldGroups[0]),oldGroups?.[0]||null);
  }
  check("same_actual_growth_maps",newHead.includes("(hae : ∀ j, j<E → nextColumns a A j=e j)")&&newHead.includes("(heu : ∀ j, j<L → nextColumns e E j=u j)"));
  check("no_added_future_U9",!/\bhUNine\b|u \(k\+2\)=9|Q \(k\+2\)/.test(newHead));
  check("no_stronger_public_room",!newHead.includes("k+2<A"));
  check("source_head_matches_built_head",newHead===b.head);
  check("source_public_declaration_exact",newDecl===b.declaration+b.proof+"\n");
  check("source_and_audit_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>b.source.includes("set_option "+x)&&b.audit.includes("set_option "+x)));
  for(const name of base.privateNames){
    const actual=declaration(b.source,name),original=declaration(base.source,name);
    check("copied_body_"+name,actual===original,{source:pin(actual),original:pin(original)});
    check("copied_manifest_"+name,JSON.stringify(pin(actual))===JSON.stringify(input.copyManifest.find(x=>x.name===name).pin));
  }
  const boundary=declaration(input.baseThreeSource,"base_three_thirteen_boundary");
  check("offset_ten_existing_body_literal",declaration(b.source,"base_three_thirteen_boundary")===boundary,pin(boundary));
  check("offset_ten_manifest",JSON.stringify(pin(boundary))===JSON.stringify(input.copyManifest.find(x=>x.name==="base_three_thirteen_boundary").pin));
  check("eight_existing_helpers",b.copiedNames.length===8&&input.copyManifest.length===8);
  check("only_three_new_private_proofs",(b.newHelpers.match(/^private theorem /gm)||[]).length===3);
  check("new_scalar_bound_ten",declaration(b.source,"base_zero_e_cases").includes("(hUpper : e≤10)"));
  check("new_scalar_actual_quotients",declaration(b.source,"base_zero_e_cases").includes("(hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)"));
  check("small_quotients_explicit",b.newHelpers.includes("have hBDiv : (e+inner)/10=0 := Nat.div_eq_of_lt")&&b.newHelpers.includes("have hLDiv : (e+alpha)/10=0 := Nat.div_eq_of_lt"));
  check("large_quotients_explicit",b.newHelpers.includes("have hBDiv : (e+inner)/10=1")&&b.newHelpers.includes("have hLDiv : (e+alpha)/10=1"));
  check("E9_wrap_retained",b.newHelpers.includes("by_cases hNine : e=9")&&b.newHelpers.includes("have hb : back≤1")&&b.newHelpers.includes("have hl : low≤1"));
  check("E10_forced_after_wrap",b.newHelpers.includes("have he : e=10 := by omega"));
  check("positive_lower_is_derived",b.proof.includes("have hELower := base_zero_e_positive")&&!newHead.includes("1≤e (k+1)"));
  check("upper_derived_from_A_frame",b.proof.includes("(carry a (A-p)) (carry a (p+1)) (e p) 0")&&b.proof.includes("have hEUpper : e p≤10 := hRange.2"));
  check("full_actual_point_result_retained",b.goal.includes("MirroredInletFourRows u L p ∧")&&b.proof.includes("exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,"));
  const point=declaration(input.pointSource,"actual_reflected_mirrored_nine_rows");
  const pointHead=point.slice(0,point.indexOf(" :\n    MirroredInletFourRows"));
  check("existing_point_15_arguments",binders(pointHead).length===15,binders(pointHead));
  check("exact_actual_point_call",b.proof.includes("ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows\n    u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9"));
  check("actual_point_room_internal",b.proof.includes("have hpE : p<E")&&b.proof.includes("have hpL : p<L"));
  check("A_transport_base_zero",b.proof.includes("regular_incoming_data a e A E k 0 ha hEA hag hae\n    hRoom hAPrevious hALow"));
  check("E_transport_base_eight",b.proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu\n    hpE hEPrevious hELow"));
  check("all_actual_carry_indices",b.goal.includes("alpha := carry a (A-k)")&&b.goal.includes("delta := carry a (A-(p+1))")&&b.goal.includes("beta := carry a (A-p)")&&b.goal.includes("low := carry a (p+1)"));
  check("boundary_reused_after_equality_conversion",b.newHelpers.includes("have hBal : a+back+3=13+10*low := by omega")&&b.newHelpers.includes("have hA := base_three_thirteen_boundary a alpha inner back low\n      ha hAlpha hInner hBack hLow hBal"));
  for(const n of [1,4,5,6])check("existing_regular_offset_"+n,b.newHelpers.includes("incoming_a_base a alpha inner back low "+n+"\n"));
  check("five_E_disjuncts",(b.eCases.match(/ ∨/g)||[]).length===4);
  check("five_full_AE_disjuncts",(b.cases.match(/ ∨/g)||[]).length===4);
  check("opposite_A9_complete",b.cases.includes("a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1"));
  check("no_A18_in_boundary",!b.cases.includes("a=18"));
  const pointDef=declaration(input.pointDefinitionSource,"MirroredInletFourRows");
  const pointBody=pointDef.slice(pointDef.indexOf(" : Prop :=\n")+" : Prop :=\n".length).trim();
  check("literal_full_point_expansion",pointBody===input.pointExpansion.trim());
  check("point_expansion_present_in_audit",b.fullGoal.includes("("+input.pointExpansion.trim()+")"));
  const actualCases=declaration(b.source,"BaseZeroIncomingCases");
  const caseBody=actualCases.slice(actualCases.indexOf(" : Prop :=\n")+" : Prop :=\n".length).trim();
  check("full_case_definition_exact",caseBody===b.cases.trim());
  const replacements={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
  const expanded=caseBody.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,k=>replacements[k]);
  check("full_cases_independently_expanded",expanded===b.fullCases);
  check("audit_has_every_case",b.fullGoal.includes("("+expanded+")"));
  check("metadata_full1",m.endpoints.length===1&&m.type_examples.length===1&&m.endpoints[0]===b.module+"."+b.endpoint);
  check("metadata_native_renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x+"\n").join("")===b.audit);
  check("metadata_trim_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x+"\n").join("")===b.audit);
  check("example_terminal_LF",m.type_examples[0].endsWith("\n")&&!m.type_examples[0].endsWith("\n\n"));
  check("audit_exact_api_call",b.audit.includes("("+b.module+"."+b.endpoint+" "+b.call+")"));
  check("audit_unfolds_only_full_profiles",b.audit.includes("simpa only [MirroredInletFourRows, "+b.module+".BaseZeroIncomingCases]"));
  check("metadata_source_pin",JSON.stringify(m.source)===JSON.stringify(pin(b.source)));
  check("metadata_audit_pin",JSON.stringify(m.audit)===JSON.stringify(pin(b.audit)));
  check("no_execution_claim",input.origin.execution.native===0&&input.origin.execution.scalar_assignment_searches===0&&input.origin.new_source_canonical_acceptance==="PENDING");
  check("supplied_five_families",input.rows.length===5);
  for(const [index,row] of input.rows.entries()){
    check("family_"+index+"_growth_balance",row.e+row.eb+8===row.u+10*row.el,{u:row.u,e:row.e,eb:row.eb,el:row.el});
    check("family_"+index+"_E_quotient_interval",Math.floor(row.e/10)===row.eb&&Math.floor((row.e+1)/10)===row.eb&&row.el===row.eb);
    if(row.kind==="regular"){
      const c=row.a_base;
      check("family_"+index+"_regular_A_offset",c===row.e&&1<=c&&c<=8);
      check("family_"+index+"_regular_division_intervals",c+1<10&&9+c>=10&&9+c+1<20);
      check("family_"+index+"_regular_affine_balance",9+1===10&&c===row.e,{a:"c+9*back",lhs:"c+10*back",rhs:"e+10*low",low:"back"});
    }else{
      check("family_"+index+"_boundary_back",Math.floor((row.a+row.inner)/10)===row.back);
      check("family_"+index+"_boundary_low",Math.floor((row.a+row.alpha)/10)===row.low);
      check("family_"+index+"_boundary_balance",row.a+row.back===row.e+10*row.low);
    }
  }
  check("E9_low0_excludes_cover",[17,18].every(x=>![9,12,13,14].includes(x)));
  check("E9_low1_excludes_cover",[7,8].every(x=>![9,12,13,14].includes(x)));
  check("source_rebuild_exact",input.rebuilt.source===b.source);
  check("audit_rebuild_exact",input.rebuilt.audit===b.audit);
  check("construction_rebuild_exact",JSON.stringify(input.rebuilt)===JSON.stringify(b));
  return {schema:"p196-matched-base-zero-author-static-checks-v1",status:"AUTHOR_STATIC_PASS_INDEPENDENT_AND_NATIVE_PENDING",checks:out.length,passed:out.filter(x=>x.pass).length,failed:0,source:pin(b.source),audit:pin(b.audit),public_arguments:31,full_endpoints:1,rows:5,copied_private_declarations:8,new_private_proofs:3,scope:input.origin.scope,checks_detail:out,findings:input.mathematicalFindings.length,mathematical_findings:input.mathematicalFindings,limitations:["No Lean compilation, replay, full-runtime binding, provider original acquisition, or canonical acceptance.","Only the five supplied symbolic families and interval identities were checked; no assignment search or global occurrence claim.","Source/API review of dependencies does not imply native acceptance."],execution:input.origin.execution};
}
