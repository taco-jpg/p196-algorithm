function reviewClockZeroSuffix(input,H){
function clockZeroReviewSetup(input,H){
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const norm=s=>s.replace(/\s+/g," ").trim();
 const ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,...detail});
 function extract(source){
  const m=[...source.matchAll(/^(?:(private)\s+)?(theorem|def|structure)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
  return m.map((x,i)=>{
   let full=source.slice(x.index,i+1<m.length?m[i+1].index:source.length);
   const cut=full.search(/\n(?=#print axioms|end [A-Za-z]|\/--|\/-!)/);
   if(cut>=0)full=full.slice(0,cut);full=full.trimEnd();
   const split=x[2]==="theorem"?full.indexOf(" := by"):full.indexOf(" :=");
   const type=split<0?full:full.slice(0,split).trimEnd(),body=split<0?null:full.slice(split+4).trim();
   return{name:x[3],kind:x[2],visibility:x[1]||"public",full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};
  });
 }
 for(const[k,r]of Object.entries(input))if(r?.pin&&typeof r.text==="string")ck("pin."+k,pinEq(H.pin(r.text),r.pin),{pin:r.pin});
 const src=input.current.text,ds=extract(src),dm=new Map(ds.map(d=>[d.name,d]));
 const old=extract(input.before.text),om=new Map(old.map(d=>[d.name,d]));
 ck("source.Std_only",same([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["Std"]));
 ck("source.namespace",src.includes("namespace W20ScalarT240.ClockZeroTwoRowSuffixFinite"));
 ck("source.no_bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 ck("source.sixteen_declarations",ds.length===16,{names:ds.map(d=>d.name)});
 const publicNames=ds.filter(x=>x.kind==="theorem"&&x.visibility==="public").map(x=>x.name);
 ck("source.three_public_theorems",same(publicNames,["two_cells_cover","endpoint_loop","arbitrary_suffix_length"]));
 ck("source.two_private_lemmas",same(ds.filter(x=>x.visibility==="private").map(x=>x.name),["path_append","repeat_loop"]));
 ck("source.prints",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),publicNames));
 for(const d of ds){
  ck("declaration."+d.name+".type_unchanged",d.type===om.get(d.name)?.type,{type_pin:d.type_pin});
  if(d.name!=="path_append")ck("declaration."+d.name+".whole_unchanged",d.full===om.get(d.name)?.full,{full_pin:d.full_pin});
 }
 const fixes=[
 {before:"      change (bounded x && decide (sourceCode x=a)) &&\n        pathB (targetCode x) b xs=true at split",after:"      change ((bounded x && decide (sourceCode x=a)) &&\n        pathB (targetCode x) b xs)=true at split"},
 {before:"      change (bounded x && decide (sourceCode x=a)) &&\n        pathB (targetCode x) c (xs++ys)=true",after:"      change ((bounded x && decide (sourceCode x=a)) &&\n        pathB (targetCode x) c (xs++ys))=true"}
 ];
 let forward=input.before.text,inverse=src;
 fixes.forEach((x,i)=>{ck("parentheses.unique_before."+i,forward.split(x.before).length===2);forward=forward.replace(x.before,x.after);});
 [...fixes].reverse().forEach((x,i)=>{ck("parentheses.unique_after."+i,inverse.split(x.after).length===2);inverse=inverse.replace(x.after,x.before);});
 ck("parentheses.whole_forward",forward===src);
 ck("parentheses.whole_inverse",inverse===input.before.text);
 const first=input.correction.value,op=first.whole_inverse;
 ck("first_correction.parent_pin",pinEq(first.before,input.parent.pin));
 ck("first_correction.child_pin",pinEq(first.after,input.before.pin));
 ck("first_correction.whole_forward",input.parent.text.split(op.before).length===2&&input.parent.text.replace(op.before,op.after)===input.before.text);
 ck("first_correction.whole_inverse",input.before.text.split(op.after).length===2&&input.before.text.replace(op.after,op.before)===input.parent.text);
 const definitions={
 code:"def code (L H l h : Nat) : Nat := 8*L+4*H+2*l+h",
 targetCoefficient:"def targetCoefficient (a : CellInput) : Nat := (a.q+a.low)%10+(a.q+a.highNext)%10",
 sourceCode:"def sourceCode (a : CellInput) : Nat := code a.low ((a.q+a.highNext)/10) a.targetLow ((targetCoefficient a+a.targetHighNext)/10)",
 targetCode:"def targetCode (a : CellInput) : Nat := code ((a.q+a.low)/10) a.highNext ((targetCoefficient a+a.targetLow)/10) a.targetHighNext",
 bounded:"def bounded (a : CellInput) : Bool := decide (a.q<19 ∧ a.low<2 ∧ a.targetLow<2 ∧ a.highNext<2 ∧ a.targetHighNext<2)",
 pathB:"def pathB : Nat → Nat → List CellInput → Bool | a,b,[] => decide (a=b) | a,b,x::xs => (bounded x && decide (sourceCode x=a)) && pathB (targetCode x) b xs",
 witness:"def witness (state s t : Nat) : List CellInput := witnessTable.getD (4*state+2*s+t) []",
 loopCell:"def loopCell (s t : Nat) : CellInput := endpointLoops.getD (2*s+t) ⟨0,0,0,0,0⟩"
 };
 for(const[k,v]of Object.entries(definitions))ck("definition."+k,norm(dm.get(k).full)===v,{expected:v});
 ck("definition.CellInput",norm(dm.get("CellInput").full)==="structure CellInput where q : Nat low : Nat targetLow : Nat highNext : Nat targetHighNext : Nat deriving DecidableEq");
 const expectedPublic={
 two_cells_cover:"theorem two_cells_cover : ∀ state : Fin 16, ∀ s t : Fin 2, (witness state.val s.val t.val).length=2 ∧ pathB state.val (code s.val s.val t.val t.val) (witness state.val s.val t.val)=true",
 endpoint_loop:"theorem endpoint_loop : ∀ s t : Fin 2, pathB (code s.val s.val t.val t.val) (code s.val s.val t.val t.val) [loopCell s.val t.val]=true",
 arbitrary_suffix_length:"theorem arbitrary_suffix_length (state : Fin 16) (s t : Fin 2) (n : Nat) (hn : 2≤n) : ∃ cells : List CellInput, cells.length=n ∧ pathB state.val (code s.val s.val t.val t.val) cells=true"
 };
 for(const[k,v]of Object.entries(expectedPublic))ck("public_type."+k,norm(dm.get(k).type)===v,{expected:v});
 for(const k of["two_cells_cover","endpoint_loop"])ck("finite_kernel."+k,dm.get(k).body==="by\n  decide +kernel");
 return{input,H,checks,ck,same,pinEq,norm,src,ds,dm,fixes,definitions,expectedPublic};
}
function clockZeroReviewSaved(ctx){
 const {input,ck,same,pinEq,dm}=ctx,g=input.graph.value,t=input.table.value;
 const tuples=s=>[...s.matchAll(/⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩/g)].map(m=>m.slice(1).map(Number));
 const cells=tuples(dm.get("witnessTable").full),literal=[];
 for(let i=0;i<cells.length;i+=2)literal.push(cells.slice(i,i+2));
 const loops=tuples(dm.get("endpointLoops").full);
 ck("table.128_literal_cells",cells.length===128);
 ck("table.64_literal_pairs",literal.length===64&&literal.every(x=>x.length===2));
 ck("table.whole_literal_identity",same(literal,t.witnesses));
 ck("table.whole_loop_identity",same(loops,t.endpoint_loops));
 ck("table.original_graph_pin",pinEq(t.original_graph,input.graph.pin));
 ck("table.index_order",t.table_index==="4*state+2*source_scalar+target_scalar");
 ck("table.field_order",same(t.cell_fields,["q","source_low","target_low","source_high_next","target_high_next"]));
 ck("graph.counts",g.edges.length===304&&g.endpoints.length===4&&g.counts.states===16&&g.counts.cell_assignments===304&&g.counts.endpoints===4);
 ck("graph.state_bits",same(g.state_bits,["source_low","source_high","target_low","target_high"]));
 ck("graph.code_literal",g.state_code==="8*L+4*H+2*l+h");
 const map=new Map(),edgeRecords=[];
 g.edges.forEach((e,i)=>{
  const key=[e.q,e.L,e.l,e.Hn,e.hn].join(",");
  ck("graph.input_unique."+i,!map.has(key));map.set(key,{edge:e,index:i});
  ck("graph.input_bounds."+i,Number.isInteger(e.q)&&0<=e.q&&e.q<19&&[e.L,e.l,e.Hn,e.hn].every(v=>v===0||v===1));
  ck("graph.output_bounds."+i,[e.source,e.target].every(v=>Number.isInteger(v)&&0<=v&&v<16)&&[e.H,e.h,e.Ln,e.ln].every(v=>v===0||v===1)&&Number.isInteger(e.R)&&0<=e.R&&e.R<=18);
  edgeRecords.push({index:i,input_tuple:[e.q,e.L,e.l,e.Hn,e.hn],source:e.source,target:e.target});
 });
 ck("graph.complete_domain_by_cardinality",map.size===304,{argument:"304 distinct bounded tuples occupy the exact 19*2*2*2*2 domain. No cell formula was evaluated."});
 const joins=[];
 t.witnesses.forEach((row,i)=>{
  const state=Math.floor(i/4),s=Math.floor((i%4)/2),targetScalar=i%2,endpoint=g.endpoints.find(e=>e.source_scalar===s&&e.target_scalar===targetScalar);
  const saved=row.map(cell=>map.get(cell.join(",")));
  ck("witness.two_cells."+i,row.length===2);
  ck("witness.first_saved_edge."+i,!!saved[0]);
  ck("witness.second_saved_edge."+i,!!saved[1]);
  ck("witness.source."+i,saved[0]?.edge.source===state);
  ck("witness.join."+i,!!saved[0]&&!!saved[1]&&saved[0].edge.target===saved[1].edge.source);
  ck("witness.endpoint."+i,!!endpoint&&saved[1]?.edge.target===endpoint.endpoint);
  joins.push({index:i,state,source_scalar:s,target_scalar:targetScalar,cells:row,stored_edge_indices:saved.map(x=>x?.index),stored_source:saved[0]?.edge.source,stored_middle:saved[0]?.edge.target,stored_target:saved[1]?.edge.target});
 });
 const loopJoins=[];
 t.endpoint_loops.forEach((cell,i)=>{
  const s=Math.floor(i/2),targetScalar=i%2,e=g.endpoints.find(x=>x.source_scalar===s&&x.target_scalar===targetScalar),saved=map.get(cell.join(","));
  ck("loop.saved_edge."+i,!!saved);
  ck("loop.source."+i,!!saved&&saved.edge.source===e?.endpoint);
  ck("loop.target."+i,!!saved&&saved.edge.target===e?.endpoint);
  loopJoins.push({index:i,source_scalar:s,target_scalar:targetScalar,endpoint:e?.endpoint,cell,stored_edge_index:saved?.index});
 });
 const originalPaths=[];
 for(const ep of g.endpoints){
  const k=2*ep.source_scalar+ep.target_scalar;
  ck("endpoint.code."+k,ep.endpoint===[0,3,12,15][k]);
  ck("endpoint.all16."+k,ep.admitted.length===16&&new Set(ep.admitted).size===16&&ep.admitted.every(v=>Number.isInteger(v)&&0<=v&&v<16)&&ep.rejected.length===0);
  ck("endpoint.16_paths."+k,ep.witnesses.length===16&&new Set(ep.witnesses.map(x=>x.state)).size===16);
  for(const w of ep.witnesses){
   let at=w.state,valid=true;const savedCells=[];
   for(const i of w.path){const e=g.edges[i];if(!e||e.source!==at){valid=false;break;}at=e.target;savedCells.push(e.q);}
   ck("endpoint.saved_path."+k+"."+w.state,valid&&at===ep.endpoint&&same(savedCells,w.cells),{length:w.path.length});
   originalPaths.push({endpoint:ep.endpoint,state:w.state,edge_indices:w.path,saved_cells:w.cells,joined_endpoint:at});
  }
 }
 return{...ctx,g,t,edgeRecords,joins,loopJoins,originalPaths};
}
function clockZeroReviewFinish(ctx){
 const {input,ck,same,pinEq,norm,src,ds,dm,g,joins,loopJoins,originalPaths,edgeRecords,checks,fixes}=ctx;
 const p=input.program.text,r=input.receipt.value,o=input.obstruction.value;
 ck("program.full_input_loop",p.includes("for(let q=0;q<19;q++)for(let L=0;L<2;L++)for(let l=0;l<2;l++)for(let Hn=0;Hn<2;Hn++)for(let hn=0;hn<2;hn++)"));
 ck("program.complete_cell_formula",p.includes("const H=Math.floor((q+Hn)/10),Ln=Math.floor((q+L)/10),R=(q+L)%10+(q+Hn)%10,h=Math.floor((R+hn)/10),ln=Math.floor((R+l)/10);"));
 ck("program.complete_edge_encoding",p.includes("edges.push({q,L,H,l,h,Ln,Hn,ln,hn,R,source:code(L,H,l,h),target:code(Ln,Hn,ln,hn)})"));
 ck("program.no_cap_binding",!/\bcapsB\b|\brows\.getD\b/.test(p));
 ck("receipt.program_pin",pinEq(r.program,input.program.pin));
 ck("receipt.graph_pin",pinEq(r.data,input.graph.pin));
 ck("receipt.original_qualification",r.status==="COMPUTED_ONCE"&&r.cell_assignments===304&&r.states===16&&r.Lean_invocations===0);
 ck("obstruction.exact_inputs",pinEq(o.data,input.graph.pin)&&pinEq(o.table,input.table.pin)&&pinEq(o.program,input.program.pin)&&pinEq(o.execution,input.receipt.pin));
 ck("obstruction.old_source_preserved",pinEq(o.source,input.before.pin));
 ck("obstruction.no_cap_existence",o.limits.includes("No original-row/physical-cap existence is proved."));
 ck("obstruction.no_target_trajectory",o.limits.includes("No restriction on the target row's subsequent trajectory is imposed."));
 const append=dm.get("path_append").full;
 ck("proof.append.corrected_hypothesis",norm(append).includes("change ((bounded x && decide (sourceCode x=a)) && pathB (targetCode x) b xs)=true at split"));
 ck("proof.append.corrected_goal",norm(append).includes("change ((bounded x && decide (sourceCode x=a)) && pathB (targetCode x) c (xs++ys))=true"));
 ck("proof.append.base_case",append.includes("have hab : a=b := of_decide_eq_true hx\n      subst a\n      exact hy"));
 ck("proof.append.induction",append.includes("exact ⟨split.1,ih (targetCode x) split.2⟩"));
 ck("proof.repeat.zero_case",dm.get("repeat_loop").full.includes("change decide (e=e)=true\n      exact decide_eq_true rfl"));
 ck("proof.repeat.successor",dm.get("repeat_loop").full.includes("path_append e e e [x] (List.replicate n x) hx ih")&&dm.get("repeat_loop").full.includes("simpa only [List.replicate_succ,List.singleton_append] using joined"));
 const a=dm.get("arbitrary_suffix_length").full;
 ck("proof.arbitrary.constructive_witness",a.includes("refine ⟨witness state.val s.val t.val ++\n    List.replicate (n-2) (loopCell s.val t.val),?_,?_⟩"));
 ck("proof.arbitrary.length",a.includes("rw [List.length_append,first.1,List.length_replicate]\n    omega"));
 ck("proof.arbitrary.same_endpoint",a.includes("exact path_append state.val (code s.val s.val t.val t.val)\n      (code s.val s.val t.val t.val)"));
 ck("proof.arbitrary.repeat_count",a.includes("(repeat_loop (code s.val s.val t.val t.val) (loopCell s.val t.val) loop (n-2))"));
 ck("scope.no_cap_or_original_row_assumption",!/\bcapsB\b|\bConstruction\b|\brows\.getD\b/.test(src));
 const failure=checks.filter(x=>!x.pass);
 const counts={checks:checks.length,passed:checks.length-failure.length,failed:failure.length,declarations:ds.length,public_theorems:3,private_lemmas:2,definitions:10,structure:1,prints:3,stored_cell_records:g.edges.length,two_cell_witnesses:joins.length,table_cells:128,endpoint_loops:4,original_saved_paths:originalPaths.length};
 return{
 comparison:{schema:"p196-clockzero-two-row-suffix-independent-comparison-v1",status:failure.length?"CHECKS_FAILED":"PASS_SOURCE_DATA_API_ONLY_NOT_INVOKED",current_source:input.current.pin,prior_source:input.before.pin,first_parent:input.parent.pin,first_correction:input.correction.pin,parentheses_correction:{operations:fixes,whole_forward_exact:true,whole_inverse_exact:true},original_graph:input.graph.pin,original_table:input.table.pin,original_program:input.program.pin,original_execution:input.receipt.pin,original_obstruction:input.obstruction.pin,counts,checks,stored_edge_input_records:edgeRecords,witness_joins:joins,endpoint_loop_joins:loopJoins,original_saved_path_joins:originalPaths,method:{new_cell_formula_evaluations:0,graph_search_or_enumeration:0,program_execution:0,Lean_invocations:0,kernel_evaluations:0,table_method:"Literal source/table equality and exact joins through existing saved edges only",formula_method:"Complete source algebra/formula mapping read; original graph program not executed"}},
 API:{schema:"p196-clockzero-two-row-suffix-complete-declarations-v1",subject:input.current.pin,declarations:ds,public_types:ds.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>({name:d.name,type:d.type,type_pin:d.type_pin})),imports:["Std"],source_status:"NOT_INVOKED",repository_theorem_dependencies:[]}
 };
}
return clockZeroReviewFinish(clockZeroReviewSaved(clockZeroReviewSetup(input,H)));
}
