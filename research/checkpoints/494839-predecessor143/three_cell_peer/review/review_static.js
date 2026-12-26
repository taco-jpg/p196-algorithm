function reviewClockZeroThreeRow(input,H){
 const checks=[],ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,...detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const[k,r]of Object.entries(input))ck("pin."+k,pinEq(H.pin(r.text),r.pin),{pin:r.pin});
 const src=input.source.text,g=input.graph.value,p=input.program.text,r=input.receipt.value;
 const marks=[...src.matchAll(/^(theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 const decls=marks.map((m,i)=>{
  let full=src.slice(m.index,i+1<marks.length?marks[i+1].index:src.length);
  const cut=full.search(/\n(?=#print axioms|end [A-Za-z])/);if(cut>=0)full=full.slice(0,cut);full=full.trimEnd();
  const split=m[1]==="theorem"?full.indexOf(" := by"):full.indexOf(" :=");
  const type=full.slice(0,split).trimEnd(),body=full.slice(split+4).trim();
  return{name:m[2],kind:m[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
 const dm=new Map(decls.map(x=>[x.name,x]));
 ck("source.five_complete_declarations",same(decls.map(x=>x.name),["targetCoefficient","zero_cell_closed","one_cell_closed","zero_boundary_impossible","one_boundary_impossible"]));
 ck("source.Std_only",same([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["Std"]));
 ck("source.namespace",src.includes("namespace W20ScalarT240.ClockZeroThreeRowCellFinite"));
 ck("source.no_bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 ck("source.no_cap_binding",!/\bcapsB\b|\bConstruction\b|\brows\.getD\b/.test(src));
 ck("source.four_prints",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),decls.filter(d=>d.kind==="theorem").map(d=>d.name)));
 ck("source.coefficient_definition",norm(dm.get("targetCoefficient").full)==="def targetCoefficient (q low highNext : Nat) : Nat := (q+low)%10+(q+highNext)%10");
 const finiteExpected={
 zero_cell_closed:"theorem zero_cell_closed : ∀ q : Fin 19, ∀ sourceHighNext targetHighNext thirdHighNext : Fin 2, ¬ ((q.val+sourceHighNext.val)/10=0 ∧ (targetCoefficient q.val 1 sourceHighNext.val+targetHighNext.val)/10=0 ∧ ((targetCoefficient q.val 1 sourceHighNext.val)%10+9+thirdHighNext.val)/10=0)",
 one_cell_closed:"theorem one_cell_closed : ∀ q : Fin 19, ∀ sourceHighNext targetHighNext thirdHighNext : Fin 2, ¬ ((q.val+sourceHighNext.val)/10=1 ∧ (targetCoefficient q.val 0 sourceHighNext.val+targetHighNext.val)/10=1 ∧ (((targetCoefficient q.val 0 sourceHighNext.val+1)%10)+thirdHighNext.val)/10=1)"
 };
 for(const[name,type]of Object.entries(finiteExpected)){
  ck("finite."+name+".complete_type",norm(dm.get(name).type)===type,{type});
  ck("finite."+name+".kernel_body",dm.get(name).body==="by\n  decide +kernel");
 }
 const common="(q sourceHighNext targetHighNext thirdHighNext : Nat) (hq : q<19) (hs : sourceHighNext<2) (ht : targetHighNext<2) (hu : thirdHighNext<2)";
 const natExpected={
 zero_boundary_impossible:`theorem zero_boundary_impossible ${common} (hQ : (q+sourceHighNext)/10=0) (hR : (targetCoefficient q 1 sourceHighNext+targetHighNext)/10=0) (hS : ((targetCoefficient q 1 sourceHighNext)%10+9+thirdHighNext)/10=0) : False`,
 one_boundary_impossible:`theorem one_boundary_impossible ${common} (hQ : (q+sourceHighNext)/10=1) (hR : (targetCoefficient q 0 sourceHighNext+targetHighNext)/10=1) (hS : (((targetCoefficient q 0 sourceHighNext+1)%10)+thirdHighNext)/10=1) : False`
 };
 for(const[name,type]of Object.entries(natExpected)){
  ck("Nat."+name+".complete_type",norm(dm.get(name).type)===type,{type});
  const finite=name.startsWith("zero")?"zero_cell_closed":"one_cell_closed";
  ck("Nat."+name+".exact_Fin_transport",norm(dm.get(name).body)===`by exact ${finite} ⟨q,hq⟩ ⟨sourceHighNext,hs⟩ ⟨targetHighNext,ht⟩ ⟨thirdHighNext,hu⟩ ⟨hQ,hR,hS⟩`);
 }
 const code=(bits)=>10*(32*bits[0]+16*bits[1]+8*bits[2]+4*bits[3]+2*bits[4]+bits[5])+bits[6];
 const states=[
 {bits:[0,1,1,1,0,1,0],code:290,finite:"one_cell_closed",wrapper:"one_boundary_impossible",third_low:0},
 {bits:[0,1,1,1,1,1,0],code:310,finite:"one_cell_closed",wrapper:"one_boundary_impossible",third_low:1},
 {bits:[1,0,0,0,0,0,9],code:329,finite:"zero_cell_closed",wrapper:"zero_boundary_impossible",third_low:0},
 {bits:[1,0,0,0,1,0,9],code:349,finite:"zero_cell_closed",wrapper:"zero_boundary_impossible",third_low:1}
 ];
 for(const s of states)ck("state.encoding."+s.code,code(s.bits)===s.code,{bits:s.bits,finite:s.finite});
 ck("graph.recorded_counts",g.state_count===640&&g.cell_count===12160&&g.cells.length===12160);
 ck("graph.qualification",g.qualification==="Necessary local suffix relaxation only; no actual-cap binding, no P196/196 closure.");
 const seen=new Set(),outdegree=Array(640).fill(0),duplicate=[],badBounds=[],badFields=[],edgeProjection=[];
 g.cells.forEach((e,i)=>{
  const tuple=[e.q,e.L,e.l,e.a,e.Hn,e.hn,e.bn,e.d],key=tuple.join(",");
  if(seen.has(key))duplicate.push(i);seen.add(key);
  if(!(Number.isInteger(e.q)&&0<=e.q&&e.q<=18&&[e.L,e.l,e.a,e.Hn,e.hn,e.bn].every(v=>v===0||v===1)&&Number.isInteger(e.d)&&0<=e.d&&e.d<10))badBounds.push(i);
  if(!([e.source,e.target].every(v=>Number.isInteger(v)&&0<=v&&v<640)&&[e.R,e.S].every(v=>Number.isInteger(v)&&0<=v&&v<=18)))badFields.push(i);
  if(Number.isInteger(e.source)&&0<=e.source&&e.source<640)outdegree[e.source]++;
  edgeProjection.push([...tuple,e.source,e.target,e.R,e.S]);
 });
 ck("graph.complete_input_domain",seen.size===12160&&duplicate.length===0&&badBounds.length===0,{domain_cardinality:"19*2^6*10=12160",duplicate_indices:duplicate,bad_bound_indices:badBounds});
 ck("graph.saved_output_fields",badFields.length===0,{bad_indices:badFields});
 const absent=outdegree.map((n,v)=>({n,v})).filter(x=>x.n===0).map(x=>x.v);
 ck("graph.exact_four_zero_outdegree",same(absent,states.map(x=>x.code)),{states:absent});
 for(const s of states){
  ck("graph.zero_outdegree."+s.code,outdegree[s.code]===0);
  ck("graph.not_prior_forbidden."+s.code,!g.knownForbidden.includes(s.code));
 }
 ck("graph.exact_six_contexts",same(g.contexts.map(c=>c.t),[1,3,5,7,9,11]));
 ck("graph.original_known_forbidden_count",g.knownForbidden.length===16&&new Set(g.knownForbidden).size===16);
 const contexts=[];
 for(const c of g.contexts){
  const rc=r.contexts.find(x=>x.t===c.t);
  ck("context."+c.t+".new_rejected",same(c.newRejected,states.map(s=>s.code)));
  ck("context."+c.t+".known_remain_rejected",c.knownViolation.length===0&&g.knownForbidden.every(v=>c.rejected.includes(v)));
  ck("context."+c.t+".rejected_partition",same([...new Set([...g.knownForbidden,...states.map(x=>x.code)])].sort((a,b)=>a-b),c.rejected));
  ck("context."+c.t+".receipt_binding",!!rc&&rc.reachable===c.reachable&&same(rc.new_rejected,c.newRejected)&&same(rc.known_violations,c.knownViolation)&&same(rc.repeat,c.repeat)&&rc.advance===c.advanceMiddle);
  ck("context."+c.t+".distance_null_for_new",states.every(s=>c.distance[s.code]===null));
  ck("context."+c.t+".new_states_not_endpoints",states.every(s=>!c.endpoints.includes(s.code)));
  contexts.push({t:c.t,advanceMiddle:c.advanceMiddle,scalar:c.scalar,carry:c.carry,endpoints:c.endpoints,newRejected:c.newRejected,knownViolation:c.knownViolation,reachable:c.reachable,rejected:c.rejected,repeat:c.repeat});
 }
 ck("program.source_cell_formula",p.includes("const H=Math.floor((q+Hn)/10),Ln=Math.floor((q+L)/10),R=(q+L)%10+(q+Hn)%10;"));
 ck("program.target_and_third_formula",p.includes("const h=Math.floor((R+hn)/10),ln=Math.floor((R+l)/10),S=(R+l)%10+d,b=Math.floor((S+bn)/10),an=Math.floor((S+a)/10),dn=(R+hn)%10;"));
 ck("program.source_target_encoding",p.includes("const source=code(L,H,l,h,a,b,d),target=code(Ln,Hn,ln,hn,an,bn,dn);"));
 ck("program.input_domain",p.includes("for(let q=0;q<=18;q++)for(let L=0;L<2;L++)for(let l=0;l<2;l++)for(let a=0;a<2;a++)for(let Hn=0;Hn<2;Hn++)for(let hn=0;hn<2;hn++)for(let bn=0;bn<2;bn++)for(let d=0;d<10;d++)"));
 ck("receipt.program_pin",pinEq(r.program,input.program.pin));
 ck("receipt.graph_pin",pinEq(r.data,input.graph.pin));
 ck("receipt.pre_boundary_pin",pinEq(r.pre_boundary,input.boundary.pin));
 ck("receipt.correction_pin",pinEq(r.parse_correction,input.correction.pin));
 ck("receipt.one_original_execution",r.function_executions===1&&r.native_invocations===0&&r.actual_cap_binding===false&&r.status==="COMPLETE_COMPUTATIONAL_ONLY");
 ck("correction.original_pin",pinEq(input.correction.value.prior_program,input.originalProgram.pin));
 ck("correction.current_pin",pinEq(input.correction.value.new_program,input.program.pin));
 ck("correction.parse_failure_qualification",input.correction.value.prior_status==="PARSE_FAILED_BEFORE_FUNCTION_EXECUTION"&&input.correction.value.model_calls===0);
 const oldLine=input.originalProgram.text.split("\n").find(x=>x.includes("const code=")),newLine=p.split("\n").find(x=>x.includes("const code="));
 ck("correction.whole_forward",input.originalProgram.text.split(oldLine).length===2&&input.originalProgram.text.replace(oldLine,newLine)===p);
 ck("correction.whole_inverse",p.split(newLine).length===2&&p.replace(newLine,oldLine)===input.originalProgram.text);
 const failed=checks.filter(x=>!x.pass);
 return{
 comparison:{schema:"p196-clockzero-three-row-cell-independent-comparison-v1",status:failed.length?"CHECKS_FAILED":"PASS_SOURCE_MATH_DATA_API_ONLY_NOT_INVOKED",source:input.source.pin,graph:input.graph.pin,program:input.program.pin,receipt:input.receipt.pin,counts:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length,declarations:5,public_theorems:4,finite_certificate_case_count_each:152,Nat_wrappers:2,print_commands:4,saved_cells:12160,new_zero_outdegree_states:4,saved_contexts:6},checks,complete_four_state_mapping:states,complete_saved_outdegree_vector:outdegree,complete_saved_cell_projection_pin:H.pin(JSON.stringify(edgeProjection)+"\n"),cell_projection_fields:["q","L","l","a","Hn","hn","bn","d","source","target","R","S"],context_bindings:contexts,program_preparation_inverse:{oldLine,newLine},method:{cell_formula_evaluations:0,original_program_executions:0,graph_searches:0,model_reexecutions:0,Lean_invocations:0,kernel_evaluations:0,saved_data_operation:"Read complete existing cell records, check field domains/uniqueness, count stored source codes, and compare recorded context memberships"}},
 API:{schema:"p196-clockzero-three-row-cell-complete-declarations-v1",subject:input.source.pin,imports:["Std"],declarations:decls,public_types:decls.filter(x=>x.kind==="theorem").map(x=>({name:x.name,type:x.type,type_pin:x.type_pin})),source_status:"NOT_INVOKED",actual_cap_binding:false}
 };
}
