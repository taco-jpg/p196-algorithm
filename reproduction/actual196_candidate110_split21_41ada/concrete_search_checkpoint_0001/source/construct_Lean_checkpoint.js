function buildConcreteCandidateLean(candidate,corpus,newEdges){
 const N=candidate.transitions.length;
 if(N!==21||candidate.terminals.length!==N)throw Error("unexpected frozen candidate shape");
 if(candidate.transitions.some(r=>r.length!==19||r.some(x=>!Number.isInteger(x)||x<0||x>=N)))throw Error("transition bounds");
 if(candidate.terminals.some(r=>r.length!==11||r.some(x=>typeof x!=="boolean")))throw Error("terminal bounds");
 const raw=Array.from({length:N},()=>[false,false,false,true]);raw[0][0]=true;
 function reach(first,alphabet,m){const q=[],seen=new Set();for(const x of first){const a=candidate.transitions[0][x];if(!seen.has(a)){seen.add(a);q.push(a);}}for(let i=0;i<q.length;i++){const a=q[i];raw[a][m]=true;for(const x of alphabet){const b=candidate.transitions[a][x];if(!seen.has(b)){seen.add(b);q.push(b);}}}return q;}
 const low=reach([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],1);
 const exceptional=reach([11],[0,11],2);
 const monitor=(m,q)=>m===0?(q<=9?1:q===11?2:3):m===1?(q<=9?1:3):m===2?(q===0||q===11?2:3):3;
 let transitionRows=0,terminalRows=0;const violations=[];
 for(let a=0;a<N;a++)for(let m=0;m<4;m++)for(let q=0;q<19;q++){
  if(m===0&&q===0)continue;transitionRows++;
  if(raw[a][m]&&!raw[candidate.transitions[a][q]][monitor(m,q)])violations.push({kind:"transition",a,m,q});
 }
 for(let a=0;a<N;a++)for(let m=0;m<4;m++)for(let c=0;c<11;c++){
  terminalRows++;const applicable=!(m===0&&(c===0||c===1)),bad=applicable&&(((m===0||m===1)&&c<=5)||(m===2&&c<=1));
  if(raw[a][m]&&bad&&candidate.terminals[a][c])violations.push({kind:"terminal",a,m,c});
 }
 if(violations.length)throw Error("new candidate safety certificate failed "+JSON.stringify(violations));
 const word=w=>"⟨["+w.pairs.join(", ")+"]"+", "+(w.center===null?"none":"some "+w.center)+"⟩";
 const matrix=rows=>rows.map(r=>"  ["+r.join(", ")+"]").join(",\n");
 const words=ws=>ws.map(w=>"  "+word(w)).join(",\n");
 const edges=es=>es.map(e=>"  ("+word(e.input)+", "+word(e.output)+")").join(",\n");
 const lean="import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\nimport P196.FoldedDFAMonitor.SafetyRows\n\n"+
"/-! A concrete 21-state search checkpoint, not an invariant certificate.\n"+
"The fixed machine accepts the actual196 seed and the retained finite positives,\n"+
"rejects the finite negatives, and has a concrete global safety certificate.\n"+
"Its original all-width closure fails at the exact displayed successor.\n"+
"All theorem bodies below remain UNCOMPILED until the separate Root gate.\n"+
"Previously accepted lower-bound and sample proofs are not reproduced. -/\n"+
"namespace Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint\n"+
"open Agent107.FoldedTransducer Agent107.FoldedDFA\n"+
"open Agent107.FoldedDFA.Encoding\n"+
"open Agent104.DFASafety.FinitePrefixCertificate\n"+
"set_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"+
"def transitions : List (List (Fin 21)) := [\n"+matrix(candidate.transitions)+"\n]\n\n"+
"def terminals : List (List Bool) := [\n"+matrix(candidate.terminals)+"\n]\n\n"+
"def delta (a : Fin 21) (q : Fin 19) : Fin 21 :=\n"+
"  (transitions.getD a.val []).getD q.val 0\n\n"+
"def booleanModel : BooleanDFA 21 where\n"+
"  positive := by decide\n"+
"  d a q b := decide (delta a q = b)\n"+
"  f a c := (terminals.getD a.val []).getD c.val false\n\n"+
"def model : DFA 21 := booleanModel.toDFA\n\n"+
"theorem one_hot : booleanModel.OneHot := by\n"+
"  intro a q\n"+
"  refine ⟨delta a q, ?_, ?_⟩\n"+
"  · change decide (delta a q = delta a q) = true\n"+
"    simp\n"+
"  · intro c hc\n"+
"    change decide (delta a q = c) = true at hc\n"+
"    exact (of_decide_eq_true hc).symm\n\n"+
"def safetyTable : List (List Bool) := [\n"+matrix(raw)+"\n]\n\n"+
"def safetyRows (a : Fin 21) (m : Agent104.DFASafety.MonitorState) : Bool :=\n"+
"  let slot := match m with | .m0 => 0 | .m1 => 1 | .m2 => 2 | .m3 => 3\n"+
"  (safetyTable.getD a.val []).getD slot false\n\n"+
"theorem safety_rows_checked :\n"+
"    Agent104.DFASafety.checkSafetyRows booleanModel safetyRows = true := by\n"+
"  decide +kernel\n\n"+
"theorem safe : Agent104.DFASafety.FinitePrefixCertificate.Safe model := by\n"+
"  exact Agent104.DFASafety.safety_rows_sound booleanModel safetyRows\n"+
"    safety_rows_checked one_hot\n\n"+
"def positiveSamples : List Word := [\n"+words(corpus.positives)+"\n]\n\n"+
"def negativeSamples : List Word := [\n"+words(corpus.negatives)+"\n]\n\n"+
"def finiteEdges : List (Word × Word) := [\n"+edges(corpus.implications)+"\n]\n\n"+
"def accepted (w : Word) : Bool := model.final (model.run model.start w.pairs) w.center\n\n"+
"def sampleCheck : Bool :=\n"+
"  positiveSamples.all accepted && negativeSamples.all (fun w => !(accepted w)) &&\n"+
"    finiteEdges.all (fun e => boolImplies (accepted e.1) (accepted e.2))\n\n"+
"theorem finite_sample_check : sampleCheck = true := by\n  decide +kernel\n\n"+
"theorem sample_counts :\n"+
"    positiveSamples.length = 20 ∧ negativeSamples.length = 229 ∧\n"+
"    finiteEdges.length = 52 := by\n  decide +kernel\n\n"+
"/-- Only newly extracted physical edges; historical input edge proofs are reused. -/\n"+
"def newPhysicalEdges : List (Word × Word) := [\n"+edges(newEdges)+"\n]\n\n"+
"theorem new_physical_edges_checked :\n"+
"    newPhysicalEdges.all (fun e => decide (Ready e.1) &&\n"+
"      decide (stepWord e.1 = e.2)) = true := by\n"+
"  decide +kernel\n\n"+
"def closureInput : Word := ⟨[11], some 18⟩\n"+
"def closureOutput : Word := ⟨[2, 11], none⟩\n\n"+
"theorem closure_input_ready : Ready closureInput := by\n  decide +kernel\n\n"+
"theorem closure_input_successor : stepWord closureInput = closureOutput := by\n  decide +kernel\n\n"+
"theorem accepts_closure_input : model.accepts closureInput := by\n"+
"  unfold DFA.accepts\n  decide +kernel\n\n"+
"theorem rejects_closure_output : ¬ model.accepts closureOutput := by\n"+
"  unfold DFA.accepts\n  decide +kernel\n\n"+
"theorem accepts_actual196_seed : model.accepts ⟨[7], some 18⟩ := by\n"+
"  unfold DFA.accepts\n  decide +kernel\n\n"+
"theorem not_closed : ¬ Agent104.DFASafety.FinitePrefixCertificate.Closed model := by\n"+
"  intro hclosed\n"+
"  have hnext := ready_step_accepted model hclosed closure_input_ready accepts_closure_input\n"+
"  rw [closure_input_successor] at hnext\n"+
"  exact rejects_closure_output hnext\n\n"+
"#print axioms safe\n#print axioms finite_sample_check\n#print axioms new_physical_edges_checked\n"+
"#print axioms accepts_actual196_seed\n#print axioms not_closed\n"+
"end Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint\n";
 return{lean,certificate:{schema:"concrete21-monitor-safety-row-construction-v1",state_count:N,rows:raw,reachable_low_states:low,reachable_exceptional_states:exceptional,selected_transition_predicates:transitionRows,terminal_predicates:terminalRows,violations,scope:"New concrete finite safety witness construction. Lean source UNCOMPILED; no theorem acceptance claimed."}};
}