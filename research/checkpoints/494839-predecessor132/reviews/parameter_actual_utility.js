function auditThirteenParametersActual(I,H) {
 const checks=[],failures=[],transports=[],guards=[],apis=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{const r={name,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);if(!pass)failures.push(name);};
 const identity=s=>{const p=H.pin(s);return {bytes:p.bytes,sha256:p.sha256};};
 const prefix="P196.W20ScalarT240.Terminal22N12ThirteenParameters",ns="W20ScalarT240.Terminal22N12ThirteenParameters";
 function declarations(text) {
  const starts=[...text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
  return starts.map((m,i)=>{let e=i+1<starts.length?starts[i+1].index:text.length;const t=text.slice(m.index,e),stop=t.search(/^#print axioms |^end /m);if(stop>=0)e=m.index+stop;
   const full=text.slice(m.index,e).trimEnd()+"\n",at=full.indexOf(" := by");if(at<0)throw Error("actual declaration "+m[1]);return {name:m[1],full,type:full.slice(0,at),body:full.slice(at+4)};});
 }
 function segment(text,name,kind) {
  const re=new RegExp("^(?:private )?"+(kind||"(?:def|theorem|structure)")+" "+name+"\\b","m"),m=text.match(re);if(!m)throw Error("missing API "+name);
  const rest=text.slice(m.index),next=rest.slice(1).search(/^(?:private )?(?:def|theorem|structure|inductive|elab|#print|end )/m);
  return (next<0?rest:rest.slice(0,next+1)).trimEnd()+"\n";
 }
 function api(key,name,kind){const src=I.sources[key],full=segment(src.text,name,kind);check("full_prior_source_pin_"+key,eq(H.pin(src.text),src.pin));apis.push({name,source:src.pin,full,identity:identity(full)});return full;}
 const text=I.actual.text,ds=declarations(text),byName=Object.fromEntries(ds.map(d=>[d.name,d]));
 check("actual_full_pin",eq(H.pin(text),I.actual.pin));
 const imports=Array.from({length:14},(_,i)=>prefix+"Step"+(22+i)).concat(["P196.W20ScalarT240.Terminal20TwelvePhase27Guard","P196.W20ScalarT240.Terminal20TwelveForwardPrefix"]);
 check("exact16_direct_imports",eq(text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),imports));
 const header=imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 100000\n\n";
 check("complete_actual_header",text.startsWith(header));
 check("complete_actual_footer",text.endsWith("end "+ns+"\n"));
 check("exact4_declarations",eq(ds.map(x=>x.name),["base_phase_lt240","caps_phase22_bad_parameters_impossible","caps_phase22_thirteen_parameters","caps_phase20_low_twelve_phase36_thirteen_parameters"]));
 check("no_bypass_or_new_finite_model",!/^\s*(axiom|unsafe|opaque)\b|\bsorry\b|\badmit\b|native_decide|skipKernel|#eval|\bpartialRaw\b|\bpartialEdgeB\b/m.test(text));
 const base="private theorem base_phase_lt240 (b s : Nat)\n    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤36) : b+s<240 := by\n  rcases hb with rfl | rfl | rfl <;> omega\n";
 check("complete_base_bound_all3_ports",ds[0].full===base);
 const generic="theorem caps_phase22_bad_parameters_impossible\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)\n    (h22 : (rows.getD (b+22) []).take 10∈badSeeds)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13) : False";
 check("complete_generic_public_type",ds[1].type===generic);
 const parameter="theorem caps_phase22_thirteen_parameters\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)\n    (V K : Nat) (hVlo : 5≤V) (hVhi : V≤16) (hK : K≤1)\n    (hV5 : V=5 → K=1) (hV16 : V=16 → K=0)\n    (h22 : (rows.getD (b+22) []).take 10=parameterSeed V K)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13) :\n    (V,K)∈allowedParameters";
 check("complete_parameter_public_type",ds[2].type===parameter);
 const genericPreamble='by\n  let Q (s : Nat) := rows.getD (b+s) []\n  change (Q 22).take 10∈badSeeds at h22\n  change (Q 27).take 7=[14,13,6,4,6,5,2] at h27\n  change (Q 36).getD 4 0=13 at h36\n  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10\n  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤10) hw10\n  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤10) hw10\n  have hlen (s : Nat) (hs : s≤36) : (Q s).length=width :=\n    (caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length\n  have crop (s k j : Nat) (hs : s≤36) (hk : k≤width) (hj : j<k) :\n      ((Q s).take k).getD j 0=(Q s).getD j 0 := by\n    exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj\n  have actualHead (s k : Nat) (hs : s≤36) (hk0 : 0<k) (hk : k≤width)\n      (ports : headDomain (b+s)=headDomain s) :\n      headDigit ((Q s).take k)∈headDomain s := by\n    unfold headDigit\n    rw [crop s k 0 hs hk hk0]\n    have original := caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)\n    change (Q s).getD 0 0∈headDomain (b+s) at original\n    rw [ports] at original\n    exact original\n';
 check("complete_same_row_crop_and_head_preamble",ds[1].body.startsWith(genericPreamble));
 for(let s=23;s<=36;s++){
  const k=s<=24?10:s<=28?9:s<=32?8:7;
  const head="  have head"+s+" : headDigit ((Q "+s+").take "+k+")∈headDomain "+s+" :=\n    actualHead "+s+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n";
  check("complete_actual_head_block_"+s,text.includes(head));
  let guard;
  if(s===27)guard='  have guard27 : parameterGuard 27 ((Q 27).take 9)=true := by\n    have fixed : ((Q 27).take 9).take 7=[14,13,6,4,6,5,2] := by\n      simpa only [List.take_take] using h27\n    change ((decide (headDigit ((Q 27).take 9)∈headDomain 27) &&\n      decide (((Q 27).take 9).take 7=[14,13,6,4,6,5,2])) && true)=true\n    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using And.intro head27 fixed\n';
  else if(s===36)guard='  have guard36 : parameterGuard 36 ((Q 36).take 7)=true := by\n    have fifth : ((Q 36).take 7).getD 4 0=13 := by\n      rw [crop 36 7 4 (by decide) hw7 (by decide)]\n      exact h36\n    change ((decide (headDigit ((Q 36).take 7)∈headDomain 36) && true) &&\n      decide (((Q 36).take 7).getD 4 0=13))=true\n    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using And.intro head36 fifth\n';
  else guard="  have guard"+s+" : parameterGuard "+s+" ((Q "+s+").take "+k+")=true := by\n    change ((decide (headDigit ((Q "+s+").take "+k+")∈headDomain "+s+") && true) && true)=true\n    simpa only [Bool.and_true, decide_eq_true_eq] using head"+s+"\n";
  check("complete_parenthesized_guard_"+s,text.includes(guard));
  guards.push({phase:s,width:k,full_head_proof:head,full_guard_proof:guard,source_hypotheses:s===27?["actual_caps_head_domain","original_or_supplied_full_phase27_prefix"]:s===36?["actual_caps_head_domain","explicit_phase36_fifth13"]:["actual_caps_head_domain"]});
 }
 for(let s=22;s<=35;s++){
  const k=s<=24?10:s<=28?9:s<=32?8:7,n=s+1,l=n<=24?10:n<=28?9:n<=32?8:7,src=s===22?"badSeeds":"pAt"+s;
  const block="  have reach"+n+" : (Q "+n+").take "+l+"∈pAt"+n+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" "+src+" pTree"+n+" (parameterGuard "+n+")\n      reach"+s+" guard"+n+" step"+s+"\n";
  check("complete_actual_transport_"+s,text.includes(block));
  const expected="theorem step"+s+" : treeStepClaim "+s+" "+src+" pTree"+n+" (parameterGuard "+n+")";
  const f=I.finiteFiles.find(f=>f.module===prefix+"Step"+s);
  check("exact_finite_step_type_"+s,f?.text.includes(expected+" := by\n"));
  check("correct_shrink_schedule_"+s,l===k-(s%4===0?1:0));
  transports.push({source_phase:s,target_phase:n,source_width:k,target_width:l,source_list:src,target_tree:"pTree"+n,guard:"parameterGuard "+n,full_actual_block:block,finite_source:f.pin,full_finite_type:expected});
 }
 check("exact_initial_actual_membership",text.includes("  have reach22 : (Q 22).take 10∈badSeeds := h22\n"));
 check("exact_empty_tree_contradiction",ds[1].body.endsWith("  simpa only [pAt36, pTree36, members, List.not_mem_nil] using reach36\n"));
 const pbody='by\n  by_contra hbad\n  have seed : (rows.getD (b+22) []).take 10∈badSeeds := by\n    rw [h22]\n    exact badSeedCover ⟨V,by omega⟩ ⟨K,by omega⟩ hVlo hVhi hV5 hV16 hbad\n  exact caps_phase22_bad_parameters_impossible width rows hc b hb hw10 seed h27 h36\n';
 check("complete_parameter_bridge_proof",ds[2].body===pbody);
 const forward=api("forward","caps_phase20_low_twelve_forward_tenth","theorem"),h27=api("h27","caps_phase20_low_twelve_phase27_prefix","theorem");
 const binderStart="    (width : Nat)",binderEnd="    (h21 : (rows.getD (b+21) []).getD 8 0=12)";
 function original14(s){const a=s.indexOf(binderStart),b=s.indexOf(binderEnd,a);if(a<0||b<0)throw Error("original14");return s.slice(a,b+binderEnd.length);}
 check("original14_binders_equal_forward",original14(ds[3].type)===original14(forward));
 check("original14_binders_equal_non_circular_h27",original14(ds[3].type)===original14(h27));
 const expectedOriginalType="theorem caps_phase20_low_twelve_phase36_thirteen_parameters\n"+original14(forward)+"\n    (h36 : (rows.getD (b+36) []).getD 4 0=13) :\n    ((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10)∈allowedParameters";
 check("complete_original15_public_type",ds[3].type===expectedOriginalType);
 const originalBody='by\n  let Q (s : Nat) := rows.getD (b+s) []\n  let V := (Q 21).getD 9 0\n  let K := highCarry (b+21) (Q 21) 10\n  have forward := Terminal20TwelveForwardPrefix.caps_phase20_low_twelve_forward_tenth\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21\n  rcases forward with ⟨_,_,_,hK,_,p22,domain,_⟩\n  change K≤1 at hK\n  change (Q 22).take 10=parameterSeed V K at p22\n  change (((Q 20).getD 9 0=6 ∧ 6≤V ∧ V≤16 ∧ (V=16→K=0)) ∨\n    ((Q 20).getD 9 0=15 ∧ 5≤V ∧ V≤15 ∧ (V=5→K=1))) at domain\n  have range : 5≤V ∧ V≤16 := by\n    rcases domain with ⟨_,lo,hi,_⟩ | ⟨_,lo,hi,_⟩ <;> omega\n  have h5 (hv : V=5) : K=1 := by\n    rcases domain with ⟨_,lo,_,_⟩ | ⟨_,_,_,endpoint⟩\n    · omega\n    · exact endpoint hv\n  have h16 (hv : V=16) : K=0 := by\n    rcases domain with ⟨_,_,_,endpoint⟩ | ⟨_,_,hi,_⟩\n    · exact endpoint hv\n    · omega\n  have p27 := (Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21).1\n  exact caps_phase22_thirteen_parameters width rows hc b hb (by omega)\n    V K range.1 range.2 hK h5 h16 p22 p27 h36\n';
 check("complete_original_same_row_composition",ds[3].body===originalBody);
 check("forward_exact8_conjunction_projection",forward.includes('(Q 21).take 10=[9,5,13,6,8,7,9,13,12,V] ∧ K≤1 ∧\n    highCarry (b+21) (Q 21) 9=(V+K)/10 ∧\n    (Q 22).take 10=[18,11,6,13,16,15,9,7,5+(V+K)/10,\n      (V+1)%10+(V+K)%10] ∧\n    ((E=6 ∧ 6≤V ∧ V≤16 ∧ (V=16 → K=0)) ∨\n     (E=15 ∧ 5≤V ∧ V≤15 ∧ (V=5 → K=1))) ∧'));
 check("h27_supplier_has_no_h27_or_h36",!/\(h27\s*:|\(h36\s*:/.test(h27.slice(0,h27.indexOf(":= by"))));
 check("h27_supplier_first_projection",h27.includes("(rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2] ∧\n    (rows.getD (b+27) []).getD 6 0=2"));
 const crop=api("crop","getD_take_before","theorem"),head=api("head","headDigit","def"),hd=api("head","HeadData","structure"),hc=api("head","caps_head_data","theorem"),domains=api("domains","headDomain","def"),actualHead=api("domains","caps_head_domain","theorem"),members=api("tree","members","def"),treeClaim=api("tree","treeStepClaim","def"),treeForward=api("tree","caps_tree_forward_mem","theorem");
 check("crop_has_length_and_index_premises",crop.includes("(hn : n≤Q.length) (hj : j<n)")&&crop.includes("(Q.take n).getD j 0=Q.getD j 0"));
 check("headDigit_actual_index0",head==="def headDigit (src : List Nat) : Nat := src.getD 0 0\n");
 check("HeadData_source_length",hd.includes("source_length : src.length = width"));
 check("caps_head_data_same_actual_rows",hc.includes("HeadData width t (rows.getD t []) (rows.getD ((t + 1) % 240) [])"));
 check("tree_forward_uses_actual_omitted_carry_transport",treeForward.includes("apply caps_guarded_forward_mem width rows hc b hb s hs k hk0 hkw")&&treeForward.includes("srcs (members dst) (fun _ _ => true) guard hsrc rfl hguard"));
 check("tree_step_quantifies_same_Fin2_carry",treeClaim.includes("∀ c : Fin 2,")&&treeClaim.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true"));
 const macro=I.sources.resolver.text.match(/elab "retainedLowTenth% "[\s\S]*?(?=\ntheorem )/)?.[0];
 check("full_resolver_source_pin",eq(H.pin(I.sources.resolver.text),I.sources.resolver.pin));
 check("resolver_exact_private_original_identity",!!macro&&macro.includes("Lean.Name.num \`_private.P196.W20ScalarT240.Terminal20LowTenthUpper 0")&&macro.includes('return Lean.mkConst name'));
 apis.push({name:"retainedLowTenth%",source:I.sources.resolver.pin,full:macro,identity:identity(macro)});
 const graph=JSON.parse(JSON.stringify(I.baseGraph.graph));
 for(const f of I.finiteFiles.concat([{module:prefix,...I.actual}]))graph[f.module]=f.text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 const direct={h27:"P196.W20ScalarT240.Terminal20TwelvePhase27Guard",forward:"P196.W20ScalarT240.Terminal20TwelveForwardPrefix",tree:"P196.W20ScalarT240.PrefixTreeMembership",crop:"P196.W20ScalarT240.Terminal20LowTenthUpper",resolver:"P196.W20ScalarT240.Terminal20LowTwelveSources",head:"P196.W20ScalarT240.OuterHead",domains:"P196.W20ScalarT240.HeadDomains"};
 for(const [key,module]of Object.entries(direct))check("retained_import_edges_"+key,eq(graph[module],I.sources[key].text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7))));
 const seen=new Set(),active=new Set(),cycles=[],missing=[];
 const external=new Set(I.external);
 function walk(u){if(external.has(u))return;if(active.has(u)){cycles.push(u);return;}if(seen.has(u))return;if(!graph[u]){missing.push(u);return;}seen.add(u);active.add(u);for(const v of graph[u])walk(v);active.delete(u);}
 walk(prefix);
 check("complete_import_closure",missing.length===0);
 check("acyclic_import_closure",cycles.length===0);
 function path(start,target){const todo=[[start]],visited=new Set();while(todo.length){const p=todo.shift(),u=p.at(-1);if(u===target)return p;if(visited.has(u))continue;visited.add(u);for(const v of graph[u]||[])todo.push(p.concat([v]));}return null;}
 const macroPath=path(direct.forward,direct.resolver),cropPath=path(direct.resolver,direct.crop),headPath=path(direct.tree,direct.head);
 check("retained_private_resolver_transitively_imported",!!macroPath&&!!cropPath);
 check("correct_OuterHead_API_origin_imported",!!headPath);
 check("all31_new_subjects_reachable",I.finiteFiles.every(f=>seen.has(f.module))&&seen.has(prefix));
 check("pending_h27_dependency_explicit",seen.has(direct.h27));
 const prints=ds.slice(1).map(d=>"#print axioms "+d.name);
 check("exact3_actual_axiom_prints",eq(text.match(/^#print axioms .+$/gm),prints));
 return {schema:"p196-phase36-thirteen-parameters-actual-independent-comparison-v1",status:failures.length?"REVIEW_BLOCKER":"PASS_SOURCE_API_ONLY",check_count:checks.length,checks,failures,
  actual_source:I.actual.pin,complete_declarations:ds.map(d=>({...d,complete_identity:identity(d.full),type_identity:identity(d.type),body_identity:identity(d.body)})),prior_api_records:apis,transport_records:transports,guard_records:guards,
  import_closure:{root:prefix,nodes:[...seen].sort(),graph:Object.fromEntries([...seen].sort().map(m=>[m,graph[m]])),missing,cycles,external:[...external].sort(),new_subjects:I.finiteFiles.map(f=>f.module).concat([prefix]),source_reviewed_h27_dependency:direct.h27,macro_import_path:macroPath,crop_import_path:cropPath,OuterHead_import_path:headPath,basis:I.baseGraph.basis},
  public_result:{original_binders:14,extra_assumption:"phase36 fifth coefficient = 13",derived_phase27_guard:true,parameter_pairs:[[5,1],[6,0],[9,1],[10,0],[10,1],[11,0],[14,1],[15,0],[15,1]],actual_parameter:"phase21 index9 coefficient and highCarry(b+21,Q21,10)",same_rows_and_base:true,phase45_filter_used:false},
  source_status:"NOT_INVOKED",Lean_invocations:0,transition_evaluations:0,subject_invocations:0,observed_axioms:null,
  qualification:"Source/API review only. The new finite certificates and actual adapter still require original compiler verification; inherited status is preserved, including the source-reviewed h27 supplier."};
}