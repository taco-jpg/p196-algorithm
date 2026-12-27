
"use strict";
return function run(input) {
  const H = new Function(input.hash_helper + ";return{utf8,sha256,gitBlob};")();
  const pin = s => ({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const P = new Function(input.parser + ";return{decl,compact,prop,spine};")();
  const C=P.compact, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  function check(id,condition,details) {
    const r={id,pass:!!condition};if(details!==undefined)r.details=details;
    checks.push(r);if(!condition)throw Error(id);
  }
  function exactDecl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m");
    const m=re.exec(s);if(!m)throw Error("Missing declaration "+name);
    const next=s.slice(m.index+m[0].length).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#(?:print|check)\b|end\s)/);
    return s.slice(m.index,next<0?s.length:m.index+m[0].length+next).trim();
  }
  function publicDecl(s,name) {
    const d=P.decl(s,"theorem "+name),start=s.indexOf("theorem "+name);
    const proof=s.indexOf(" := by\n",start);
    if(proof<0)throw Error("Missing proof separator "+name);
    const head=s.slice(start+("theorem "+name).length,proof).trim();
    d.result=head.slice(d.domain.length).trim().replace(/^:\s*/,"");
    return d;
  }
  const ns="P196.Direct196Nongrowth.OlderThirdWidthEighteenForwardCenter";
  const actualNS="P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenForward";
  const oldIntro="/-!\nSOURCE_ONLY_UNCOMPILED_PARTIAL.\nThis source records the proposed normalized-center component only.\nThe eight-edge forward conclusion and actual24 consumer are not claimed here.\n-/";
  const intro="/-!\nSOURCE_ONLY_UNCOMPILED.\nThe eight-step implication is proved through actual local head and center-window\nidentities. The closed arithmetic check ranges over ten normalized center values;\nno full folded-word enumeration is used by the proof.\n-/";
  const oldOpen="open DecimalDigits FoldedDecimal DecimalZeroGap\n";
  const newOpen="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
  const prefix=input.fragments.partial_source.slice(0,input.fragments.partial_source.indexOf("\n#print axioms")).replace(oldIntro,intro).replace(oldOpen,newOpen);
  const generic=prefix+"\n"+input.fragments.head_helpers+"\n"+input.fragments.window_helpers+"\n"+input.fragments.core+input.fragments.tail+
    "\n\n#print axioms physical_normalized_fourteen_center\n#print axioms physical_fourteen_center_forward\nend "+ns+"\n";
  const norm=publicDecl(generic,"physical_normalized_fourteen_center");
  const forward=publicDecl(generic,"physical_fourteen_center_forward");
  const literal="[[10,11,8,5,6,6],[10,11,8,5,6,15],\n   [10,11,8,5,15,6],[10,11,8,5,15,15]]";
  const ga="import "+ns+"\n\n"+newOpen+"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nexample "+norm.domain+" :\n"+norm.result+" := by\n  exact "+ns+".physical_normalized_fourteen_center "+norm.names.join(" ")+"\n\nexample "+forward.domain.replaceAll("fourteenIncomingPrefixes",literal)+" :\n"+forward.result+" := by\n  exact "+ns+".physical_fourteen_center_forward "+forward.names.join(" ")+"\n\n#print axioms "+ns+".physical_normalized_fourteen_center\n#print axioms "+ns+".physical_fourteen_center_forward\n";
  const parent=P.decl(input.contexts.ng_source,"theorem actual196_older_third_four_nongrowing_history");
  const parentAudit=P.decl(input.contexts.ng_audit,"example");
  const ast=P.prop(parent.result), aast=P.prop(parentAudit.result);
  const needle="N = T+1 ∧ L = T+5";
  const extension=" ∧\n                  (L = 18 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)";
  check("source.unique.final.same_X_node",ast.right.raw.split(needle).length===2);
  check("audit.unique.final.same_X_node",aast.right.raw.split(needle).length===2);
  const branch=ast.right.raw.replace(needle,needle+extension);
  const abranch=aast.right.raw.replace(needle,needle+extension);
  const actual=input.fragments.actual_header+"\n"+input.fragments.actual_helpers+
    "\n\ntheorem actual196_older_third_width_fourteen_forward\n    "+parent.domain+" :\n    ("+parent.result+") ∧\n    ("+branch+") := "+input.fragments.actual_proof+
    "\n\n#print axioms actual196_older_third_width_fourteen_forward\nend "+actualNS+"\n";
  const scope=input.fragments.actual_header.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")).join("\n");
  const aa="import "+actualNS+"\n"+scope+"\n\n#check @"+actualNS+".actual196_older_third_width_fourteen_forward\n\nexample "+parent.domain+" :\n    ("+parentAudit.result+") ∧\n    ("+abranch+") := by\n  exact "+actualNS+".actual196_older_third_width_fourteen_forward "+parent.names.join(" ")+"\n\n#print axioms "+actualNS+".actual196_older_third_width_fourteen_forward\n";
  const files={
    "generic/OlderThirdWidthEighteenForwardCenter.lean.txt":generic,
    "generic/ImportedAudit.lean.txt":ga,
    "actual/ActualElevenOlderThirdWidthFourteenForward.lean.txt":actual,
    "actual/ImportedAudit.lean.txt":aa
  };
  const outputs={};

  for(const [path,body]of Object.entries(files)) {
    outputs[path]=pin(body);
    check("output.exact."+path,eq(outputs[path],input.expected_outputs[path]),outputs[path]);
    check("output.no_proof_holes."+path,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(body));
    check("output.no_custom_axiom."+path,!/^\s*axiom\b/m.test(body));
    check("output.explicit_scope."+path,body.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
    check("output.unchanged_profile."+path,body.includes("set_option maxHeartbeats 4000000")&&body.includes("set_option maxRecDepth 100000")&&body.includes("set_option Elab.async false"));
  }
  for(const [name,body]of Object.entries(input.contexts))
    check("context.pin."+name,eq(pin(body),input.context_pins[name]),input.context_pins[name]);
  check("generic.foundation_only",eq(generic.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  check("generic.full4",norm.names.length===4);
  check("generic.full3",forward.names.length===3);
  check("generic.normalized_let_complete",norm.result.includes("let x :=")&&norm.result.includes("nextColumns m 14 7 = 2 * x")&&norm.result.endsWith("(x = 3 → m 6 = 3 ∨ m 6 = 12)"));
  const partialNorm=publicDecl(input.fragments.partial_source,"physical_normalized_fourteen_center");
  check("generic.normalized_partial_public_type_retained",C(norm.domain+norm.result)===C(partialNorm.domain+partialNorm.result));
  check("generic.forward_exact_domain",C(forward.domain)===C("(m : Nat → Nat) (hm : Admissible 14 m) (hPrefix : [m 0,m 1,m 2,m 3,m 4,m 5] ∈ fourteenIncomingPrefixes)"));
  check("generic.forward_exact_result",C(forward.result)===C("(iterPairs m 14 8).1 = 18 ∧ ((iterPairs m 14 8).2 5 = 14 → m 6 = 3 ∨ m 6 = 12)"));
  check("generic.complete_two_audits",(ga.match(/^example /gm)||[]).length===2&&(ga.match(/^#print axioms /gm)||[]).length===2);
  check("generic.audit_full4_result",ga.includes(norm.domain+" :\n"+norm.result));
  check("generic.audit_full3_expansion",ga.includes(forward.domain.replaceAll("fourteenIncomingPrefixes",literal)+" :\n"+forward.result));
  check("generic.closed_center_check",exactDecl(generic,"center_fifth_forces_three").includes("∀ x : Fin 10, centerFifth x.val = 14 → x.val = 3 := by\n  decide"));
  check("generic.no_fullword_census_proof",!generic.includes("Fin 19")&&!generic.includes("Fin 76")&&!generic.includes("List.range 19"));
  check("generic.scope_repair_exact",generic.replace(newOpen,oldOpen)===input.history.generic_source_before_scope);
  check("generic.audit_scope_repair_exact",ga.replace(newOpen,oldOpen)===input.history.generic_audit_before_scope);
  const act=P.decl(actual,"theorem actual196_older_third_width_fourteen_forward"),actTree=P.prop(act.result);
  check("actual.same24_domain",act.names.length===24&&C(act.domain)===C(parent.domain));
  check("actual.whole_parent_exact",actTree.left.raw===parent.result);
  check("actual.only_same_X_extension",actTree.right.raw.replace(needle+extension,needle)===ast.right.raw);
  check("actual.audit_whole_parent_exact",P.prop(P.decl(aa,"example").result).left.raw===parentAudit.result);
  check("actual.audit_only_same_X_extension",P.prop(P.decl(aa,"example").result).right.raw.replace(needle+extension,needle)===aast.right.raw);
  check("actual.parent_24_call",act.body.includes(parent.names.join(" ")));
  check("actual.same_witness_reuse",act.body.includes("w,Q,hWRecord,hNongrowing")&&act.body.includes("x,T,hx,hT12,hXW,hPred,hSixCut,hFiveCut,hPairs")&&act.body.includes("hXGrow,hQT,hClocks,hNT,hLT,?_"));
  check("actual.room_is_derived",act.body.includes("have hN14 : N = 14 := by omega")&&act.body.includes("have ht29 := current_eighteen_time t d hd18"));
  check("actual.no_new_witness",!act.body.includes("canonical_exists"));
  check("actual.domain_no_new_center_or_clock_premise",!act.domain.includes("M1")&&!act.domain.includes("18")&&!act.domain.includes("carry"));
  check("actual.final_width_transport_explicit",act.body.includes("simpa only [hN14] using hCenter14"));
  check("actual.canonical_bridge_exact",exactDecl(actual,"canonical_forward_center").includes("iterPairs_representation (orbit 196 (t-8)) m M 14 8 hm")&&exactDecl(actual,"canonical_forward_center").includes("(LychrelCertificates.orbit_add 196 (t-8) 8).symm")&&exactDecl(actual,"canonical_forward_center").includes("canonical_columns_agree"));
  check("actual.complete_expanded_full24_audit",(aa.match(/^example /gm)||[]).length===1&&(aa.match(/^#print axioms /gm)||[]).length===1);
  check("actual.orbit_namespace_exact_inverse",actual.replace("LychrelCertificates.orbit_add","Lychrel196.orbit_add")===input.history.actual_source_before_orbit_namespace);
  const orbitAt=input.contexts.foundation.indexOf("theorem orbit_add");
  check("Foundation.orbit_add_exact_namespace",input.contexts.foundation.slice(0,orbitAt).lastIndexOf("namespace LychrelCertificates")>input.contexts.foundation.slice(0,orbitAt).lastIndexOf("end LychrelCertificates"));
  const apiNames=["carry_congr_upto","folded_carry_transition","folded_emission_no_overflow","folded_emission_overflow","even_center_overflow","odd_center_no_overflow","carry_bounded","admissible_next","canonical_admissible","outer_small_no_overflow","outer_large_overflow","iterPairs_representation","orbit_add","numeric196_width_bounds"];
  for(const name of apiNames) {
    const body=exactDecl(input.contexts.foundation,name);
    check("Foundation.exact_supplier."+name,body.length>20&&(generic+actual).includes(name),pin(body));
  }
  check("Foundation.canonical_uniqueness_supplier",exactDecl(input.contexts.canonical_api,"canonical_columns_agree").includes("∀ i, i < L → columnSum d L i = columnSum e W i"));
  const iterIndex=input.contexts.foundation.indexOf("def iterPairs");
  check("Foundation.iterPairs_scope",input.contexts.foundation.slice(0,iterIndex).lastIndexOf("namespace OverflowCarryNormalization")>input.contexts.foundation.slice(0,iterIndex).lastIndexOf("end OverflowCarryNormalization"));
  check("actual.iteration_scope",actual.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"));
  check("generic.iteration_scope",generic.includes(newOpen)&&ga.includes(newOpen));
  const structural=[
    ["actual.low_five_transport","carry_congr_upto q (fun j => (headFive q)[j]!) 5 hPrefix i hi"],
    ["actual.reflected_head","folded_carry_transition q L 4"],
    ["actual.mirrored_growth_emission","L-1-(i-1) = L-i"],
    ["actual.normalized_center","physical_normalized_fourteen_center m hm h0 hM5Cases"],
    ["actual.centre_even","FoldedDecimal.even_center_overflow q 8 hGrow"],
    ["actual.centre_odd","FoldedDecimal.odd_center_no_overflow q 7 hZero"],
    ["actual.last_fifth","final_growth_fifth_bridge e he hEOne"],
    ["actual.final_state","hIter8 : iterPairs m 14 8 = (18,d)"],
    ["actual.scalar_link","center_fifth_forces_three ⟨x,Nat.lt_succ_of_le hx⟩ hCenter14"]
  ];
  for(const [id,text]of structural)check("generic."+id,generic.includes(text));

  const carry=p=>{const c=[0];for(let i=0;i<p.length;i++)c.push(Math.floor((p[i]+c[i])/10));return c;};
  const back=(p,b)=>{const a=[0,0,0,0,b];for(let i=3;i>=0;i--)a[i]=Math.floor((p[i+1]+a[i+1])/10);return a;};
  const nongrowHead=(p,b)=>{const l=carry(p),r=back(p,b);return p.map((x,i)=>(x+l[i])%10+(x+r[i])%10);};
  const growHead=(p,b)=>{const l=carry(p),r=back(p,b);return[p[0]%10+1,...p.slice(1).map((x,j)=>(x+l[j+1])%10+(p[j]+r[j])%10)];};
  function ng(low,p){const[a,b,c]=p,u=Math.floor((a+low)/10),v=Math.floor((b+u)/10),w=Math.floor((c+v)/10),z=Math.floor((b+w)/10);return[(a+low)%10+(a+z)%10,(b+u)%10+(b+w)%10,2*((c+v)%10)];}
  function og(four,low,p){const[a,b,c]=p,u=Math.floor((a+low)/10),v=Math.floor((b+u)/10),w=Math.floor((c+v)/10),z=Math.floor((b+w)/10),r=Math.floor((a+z)/10);return[(a+low)%10+(four+r)%10,(b+u)%10+(a+z)%10,(c+v)%10+(b+w)%10];}
  function eg(four,low,p){const[a,b,c]=p,u=Math.floor((a+low)/10),v=Math.floor((b+u)/10),w=Math.floor((c+v)/10),z=Math.floor((c+w)/10),r=Math.floor((b+z)/10),s=Math.floor((a+r)/10);return[(a+low)%10+(four+s)%10,(b+u)%10+(a+r)%10,(c+v)%10+(b+z)%10,2*((c+w)%10)];}
  function fg(four,low,p){const[a,b,c,d]=p,u=Math.floor((a+low)/10),v=Math.floor((b+u)/10),w=Math.floor((c+v)/10),z=Math.floor((d+w)/10),r=Math.floor((c+z)/10),s=Math.floor((b+r)/10),h=Math.floor((a+s)/10);return(a+low)%10+(four+h)%10;}
  const windows=[];
  for(let x=0;x<10;x++){
    const k=[12,6+x,2*x],j=ng(1,k),c=ng(0,j),b=ng(0,c),f=ng(1,b),a=og(17,1,f),e=eg(13,1,a),D5=fg(4,0,e);
    const row={x,k,j,c,b,f,a,e,D5};windows.push(row);
    check("closed.center_window."+x,eq(row,input.diagnostics.window_table[x]),row);
    check("closed.center_implication."+x,D5!==14||x===3);
  }
  const centerOutputs=windows.map(x=>x.D5);
  check("closed.ten_output_vector",eq(centerOutputs,[13,5,6,14,7,7,9,10,11,12]),centerOutputs);
  const normalized=[];
  for(let beta=0;beta<=1;beta++)for(let z=0;z<=18;z++){
    const c7=Math.floor((z+beta)/10),c8=Math.floor((z+c7)/10),x=(z+c7)%10;
    const lhs=(z+beta)%10+(6+9*beta+c8)%10;
    const row={z,beta,x,k6:lhs,k7:2*x};
    normalized.push(row);
    check("closed.normalized_scalar."+beta+"."+z,lhs===6+x&&(x!==3||z===3||z===12),row);
  }
  for(let a=0;a<2;a++){
    check("closed.initial_low."+a,carry([10,11,8,5,6+9*a])[5]===a);
    for(let b=0;b<2;b++){
      check("closed.initial_head."+a+"."+b,eq(growHead([10,11,8,5,6+9*a],b),[1,3,10,13,11]));
      check("closed.initial_fifth."+a+"."+b,(6+9*b+a)%10+(6+9*a+b)%10===12);
    }
  }
  for(const[key,p,b,out]of[["KJ",[1,3,10,13,11],1,[2,7,1,8,4]],["JC",[2,7,1,8,4],0,[4,14,2,16,8]],["CB",[4,14,2,16,8],1,[9,8,6,12,18]],["BF",[9,8,6,12,18],0,[18,16,13,5,17]]])
    check("closed.head."+key,eq(nongrowHead(p,b),out));
  for(let b=0;b<2;b++){
    check("closed.head.FA."+b,eq(growHead([18,16,13,5,17],b),[9,16,11,9,13]));
    check("closed.head.AE."+b,eq(growHead([9,16,11,9,13],b),[10,6,9,2,4]));
    check("closed.A_clock."+b,Math.floor((9+back([9,16,11,9,13],b)[0])/10)===1);
  }
  let fifthCases=0;
  for(let c=0;c<2;c++){
    const value=(12+1)%10+(12+c)%10;
    check("closed.first_fifth_bounds."+c,5<=value&&value<=6);fifthCases++;
    for(let q=5;q<=6;q++){const v=q%10+(q+c)%10;check("closed.second_fifth_bounds."+c+"."+q,10<=v&&v<=13);fifthCases++;}
    for(let q=10;q<=13;q++){const v=q%10+(q+c)%10;check("closed.third_fifth_bounds."+c+"."+q,v<=7);fifthCases++;}
  }
  function foldedStep(q){
    const cs=carry(q),digits=q.map((x,i)=>(x+cs[i])%10);
    if(cs[q.length])digits.push(cs[q.length]);
    return{q:digits.map((x,i)=>x+digits[digits.length-1-i]),clock:cs[q.length],cs};
  }
  const suppliedChecks=[];
  for(const record of input.diagnostics.supplied76){
    const id=record.a+"."+record.b+"."+record.z;
    let q=record.rows[0].q.slice(),clocks=[];
    const states=[];
    for(let i=0;i<9;i++){
      const cs=carry(q),saved=record.rows[i];
      if(!eq(q,saved.q)||!eq(cs,saved.cs)||q.length!==saved.width)throw Error("supplied whole row "+id+"."+i);
      states.push(q);
      if(i<8){const r=foldedStep(q);clocks.push(r.clock);q=r.q;}
    }
    check("supplied76.exact_rows."+id,true);
    check("supplied76.clocks_and_width."+id,eq(clocks,[1,0,0,0,0,1,1,1])&&eq(clocks,record.clocks)&&states[8].length===18);
    const M=states[0],beta=carry(M)[6],x=(M[6]+Math.floor((M[6]+beta)/10))%10;
    check("supplied76.normalized_link."+id,states[1][6]===6+x&&states[1][7]===2*x);
    const expected=windows[x];
    check("supplied76.local_windows."+id,eq(states[1].slice(5,8),expected.k)&&eq(states[2].slice(5,8),expected.j)&&eq(states[3].slice(5,8),expected.c)&&eq(states[4].slice(5,8),expected.b)&&eq(states[5].slice(5,8),expected.f)&&eq(states[6].slice(5,8),expected.a)&&eq(states[7].slice(5,9),expected.e));
    check("supplied76.final_fifth."+id,states[8][5]===expected.D5&&(states[8][5]!==14||record.z===3||record.z===12));
    suppliedChecks.push({prefix:M.slice(0,6),center:record.z,normalized:x,current_fifth:states[8][5]});
  }
  check("supplied76.complete_fixed_input_count",input.diagnostics.supplied76.length===76);
  const quadDef=exactDecl(input.contexts.w_source,"fiveQuadruples");
  const quadExpr=quadDef.slice(quadDef.indexOf(":=")+2).trim().replaceAll("(","[").replaceAll(")","]");
  const quads=JSON.parse(quadExpr);
  const admissiblePrefixes=quads.filter(q=>q[0][1]===11).map(q=>q[0]);
  const four=JSON.parse(literal);
  check("actual.five_quadruples_complete",quads.length===5);
  check("actual.retained_four_M_prefixes",eq(admissiblePrefixes,four),admissiblePrefixes);
  for(let i=0;i<quads.length;i++)check("actual.closed_profile_implication."+i,quads[i][0][1]!==11||four.some(p=>eq(p,quads[i][0])));
  check("actual.width14_from_L18",18-4===14);
  check("actual.time29_from_width18",2*18-7===29&&29>=8);

  const findings=[
    {id:"F01",statement:"The normalized scalar uses the actual M carry at6 and actual reflected center; both beta bits are retained."},
    {id:"F02",statement:"Exactly the four retained M prefixes are accepted by the three-argument physical endpoint; no future digit premise is added to that domain."},
    {id:"F03",statement:"The first physical endpoint explicitly derives K6=6+x and K7=2x from admissibility, the growing outer coefficient and M5=6 or15."},
    {id:"F04",statement:"The ten-value check has fifth outputs13,5,6,14,7,7,9,10,11,12, so only x3 gives14."},
    {id:"F05",statement:"x3 implies M6=3 or12 for both actual carry bits; M6=0 and the beta1/M6=9 wrap remain until the final fifth guard is used."},
    {id:"F06",statement:"All eight width/clock transitions are derived from actual first-five coefficients and carries, including the B outer9 zero-clock case and A outer9 growing case."},
    {id:"F07",statement:"The local window bridges use exact Foundation reflected equations and carry recurrences; no hypothetical substitute predecessor is introduced."},
    {id:"F08",statement:"The 76 supplied complete folded rows are supplemental diagnostic data. They do not appear as a full-word census in the Lean proof."},
    {id:"F09",statement:"The generic source imports Foundation only. Its result refers to the original iterPairs definition in OverflowCarryNormalization."},
    {id:"F10",statement:"The missing namespace open in the first generic draft is retained as a static review finding, with two exact +27-byte inverses. No native failure is asserted."},
    {id:"F11",statement:"The normalized endpoint's result-side let binding is complete in the current literal audit. The initial unpublished parser draft is retained separately."},
    {id:"F12",statement:"The actual source preserves all24 original caller inputs and the entire nongrowing-history result, byte for byte in the parent conjunct."},
    {id:"F13",statement:"The new implication is appended inside the existing SAME X record under M1=11 and L18; the retained J,K,M,S,V,W,X witnesses are not replaced."},
    {id:"F14",statement:"L=N+4 with L18 derives N14. The accepted numeric196 width bound derives t>=29 and therefore the required eight-step time identity."},
    {id:"F15",statement:"The same retained five-quadruple record supplies one of the four M prefixes. No extra current, clock or room hypothesis is added."},
    {id:"F16",statement:"iterPairs_representation transports the actual M at t-8 forward eight steps, and canonical_columns_agree identifies the result with the supplied current d."},
    {id:"F17",statement:"The final equality is transported explicitly from columnSum m14 to columnSum mN using the internally derived width equality."},
    {id:"F18",statement:"The expanded full24 audit keeps the entire old audit result and changes only the corresponding final SAME-X implication."},
    {id:"F19",statement:"Prior NG875+17 and W1048+19 source reviews are reused as separate authorities; their certificates are not rerun by this author program."},
    {id:"F20",statement:"All new results are source-only. This DATA execution invokes no Lean, native checker, provider-original acquisition or ref operation."},
    {id:"F21",statement:"The actual orbit-add call now uses the exact Foundation namespace LychrelCertificates. Its single +9-byte correction has an exact inverse; the public24 statement and audit are unchanged."}
  ];
  const endpointRecords=[
    {path:"generic/ENDPOINTS.json",module:ns,source:outputs["generic/OlderThirdWidthEighteenForwardCenter.lean.txt"],audit:outputs["generic/ImportedAudit.lean.txt"],endpoints:[{name:ns+".physical_normalized_fourteen_center",arguments:norm.names,domain:norm.domain,result:norm.result},{name:ns+".physical_fourteen_center_forward",arguments:forward.names,domain:forward.domain,result:forward.result}],literal_imports:["P196.Foundations.LychrelDigitSums"]},
    {path:"actual/ENDPOINTS.json",module:actualNS,source:outputs["actual/ActualElevenOlderThirdWidthFourteenForward.lean.txt"],audit:outputs["actual/ImportedAudit.lean.txt"],endpoints:[{name:actualNS+".actual196_older_third_width_fourteen_forward",arguments:act.names,domain:act.domain,result:act.result}],literal_imports:["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory","P196.Direct196Nongrowth.OlderThirdWidthEighteenForwardCenter"]}
  ];
  for(const e of endpointRecords){
    const path=e.path;delete e.path;
    e.status="SOURCE_ONLY_UNCOMPILED";e.native=0;
    e.dependencies=e.module===ns?{foundation:input.dependency_status.foundation}:input.dependency_status;
    files[path]=JSON.stringify(e,null,2)+"\n";outputs[path]=pin(files[path]);
  }
  return {
    schema:"p196.forward-center.author-data.v1",
    status:"PASS_SOURCE_ONLY",
    passed:checks.length,failed:0,findings_count:findings.length,
    native:0,provider_original_acquisitions:0,ref_mutations:0,
    source_review_not_native:true,
    outputs,checks,findings,
    mathematical_data:{
      normalized_cases:normalized,
      ten_window_rows:windows,
      retained_actual_prefixes:admissiblePrefixes,
      supplied_fixed_word_checks:suppliedChecks,
      diagnostic_qualification:"The supplied76 fixed folded rows are not a theorem basis or actual196 realization claim."
    },
    reused_reviews:input.reused_reviews,
    prefreeze_history:input.history.prefreeze,
    scope_repair:input.history.scope_repair,
    generated_files:files
  };
};
