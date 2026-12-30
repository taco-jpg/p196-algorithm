function reviewActualGuardedTripleForests(input,H) {
 const checks=[];function ck(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(name);}
 const extract=function exactDeclarations(t,module,path,ck){
 
 const starts=[...t.matchAll(/^(?:(private) )?(theorem|lemma|def|abbrev|structure|inductive) ([A-Za-z0-9_]+)\b/gm)],out=[],ns=t.match(/^namespace (\S+)/m)?.[1];
 for(let j=0;j<starts.length;j++){
  const m=starts[j],end=j+1<starts.length?starts[j+1].index:t.length;
  let tail=t.slice(m.index,end),stop=tail.search(/^(?:\/--|\/-!|#print axioms |end )/m);if(stop>=0)tail=tail.slice(0,stop);
  const full=tail.trimEnd()+"\n",kind=m[2],name=m[3];let k,sep;
  if((kind==="def"||kind==="abbrev")&&full.includes("\n  |")){k=full.indexOf("\n  |");sep="\n";}
  else if(kind==="structure"||kind==="inductive"){k=full.indexOf(" where");sep=" where";}
  else if((kind==="theorem"||kind==="lemma")&&full.includes(":= by\n")){k=full.indexOf(":= by\n");sep=":=";}
  else{k=full.indexOf(":=");sep=":=";}
  if(k<0)throw Error("missing declaration separator "+module+"."+name);
  const type=full.slice(0,k),body=full.slice(k+sep.length);
  ck("reconstruct."+module+"."+name,type+sep+body===full);
  ck("interval."+module+"."+name,t.slice(m.index,m.index+full.length)===full);
  out.push({name,kind,private:!!m[1],module,namespace:ns,qualified_name:ns+"."+name,source:H.pin(t),source_file:path,start_byte:H.pin(t.slice(0,m.index)).bytes,end_byte:H.pin(t.slice(0,m.index+full.length)).bytes,full,type,separator:sep,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
};
 const files={},decls={};
 for(const rec of input.sources){
  ck("source_pin."+rec.module,JSON.stringify(H.pin(rec.text))===JSON.stringify(rec.pin));
  files[rec.module]=rec;
  decls[rec.module]=extract(rec.text,rec.module,rec.path,ck);
 }
 const subject=files[input.subject],t=subject.text,own=decls[input.subject];
 ck("three_complete_declarations",own.length===3);
 ck("exact_names",own.map(x=>x.name).join(",")==="guardedTripleForestStepClaim,append_guarded_triple_sources,caps_guarded_triple_forests_forward_mem");
 ck("exact_direct_import",t.match(/^import .+$/gm).join("\n")==="import P196.W20ScalarT240.PrefixTreeThreeDepth");
 ck("two_prints",JSON.stringify([...t.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["append_guarded_triple_sources","caps_guarded_triple_forests_forward_mem"]));
 ck("no_proof_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(t));
 const called=[];
 for(const spec of input.called){
  const matches=decls[spec.module].filter(x=>x.name===spec.name);
  ck("unique_called."+spec.name,matches.length===1);
  called.push(matches[0]);
 }
 const pieces=[
 ["both_fin2_inlets","∀ c : Fin 2,"],
 ["source_gate_in_certificate","gate q c.val=true →"],
 ["exact_partial_edge","partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →"],
 ["same_output_double_trim","guardOne (trimLast (trimLast ((partialRaw s q c.val).drop (advance s))))=true →"],
 ["whole_three_way_bool","(forestContains (trimLast (trimLast ((partialRaw s q c.val).drop (advance s)))) oneDst ||\n       (forestContains (trimLast ((partialRaw s q c.val).drop (advance s))) twoDst ||\n        forestContains ((partialRaw s q c.val).drop (advance s)) threeDst))=true"],
 ["original_caps_premise","(hc : capsB width rows=true)"],
 ["exact_offsets","(hb : b=0 ∨ b=80 ∨ b=160)"],
 ["phase_bound","(s : Nat) (hs : s≤52)"],
 ["depth_bounds","(k : Nat) (hk0 : 0<k) (hkw : k≤width)"],
 ["source_membership","(hsrc : (rows.getD (b+s) []).take k∈srcs)"],
 ["actual_gate_inlet","(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2=true)"],
 ["actual_edge_call","caps_window_partial_edge width rows hc b hb s hs k hk0 hkw"],
 ["forward_call","have hf := partial_edge_forward s src dst inward he"],
 ["bound_witness","let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩"],
 ["exact_member_instantiation","(List.all_eq_true.mp (hstep c) src hsrc)"],
 ["exact_destination_rewrite","rw [←hf.2] at certificate"],
 ["actual_next_length","(caps_head_data width rows hc (b+(s+1)) ht).source_length"],
 ["first_crop","trim_take_eq _ _ (by rw [hlen]; omega)"],
 ["second_crop_depth","have hdepth : ((k-advance s)-1)-1=(k-advance s)-2 := by omega"],
 ["gate_edge_guard_all_used","have hEither := certificate hgate he htrimGuard"],
 ["first_membership_branch","exact Or.inl (by simpa only [htrim2] using membership)"],
 ["second_membership_branch","exact Or.inr (Or.inl (by simpa only [htrim1] using membership))"],
 ["third_membership_branch","exact Or.inr (Or.inr (forest_contains_mem _ threeDst hThree))"],
 ["source_append_exact","exact ⟨hx c,hy c⟩"]
 ];
 for(const [name,text] of pieces)ck(name,t.includes(text));
 const pool=new Map(input.inherited_graph.records.map(x=>[x.module,x]));
 for(const s of input.sources){
  const old=pool.get(s.module);
  pool.set(s.module,{...(old||{}),module:s.module,imports:[...s.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),
    source:s.pin,full_source_file:s.path,...(s.module===input.subject?{status:"SOURCE_ONLY_NOT_INVOKED"}:{})});
 }
 const done=new Set(),active=new Set(),order=[],external=new Set();
 function walk(m){
  if(done.has(m))return;
  if(!m.startsWith("P196.")){external.add(m);return;}
  ck("closure_resolves."+m,pool.has(m));
  ck("closure_acyclic."+m,!active.has(m));active.add(m);
  for(const d of pool.get(m).imports)walk(d);
  active.delete(m);done.add(m);order.push(m);
 }
 walk(input.subject);
 const graph={schema:"p196-guarded-triple-forests-independent-closure-v1",root:input.subject,
  records:order.map(m=>pool.get(m)),topological_order:order,external:[...external],
  qualification:"Source/import projection only. Every inherited qualification is retained; no native acceptance is inferred."};
 const api={schema:"p196-guarded-triple-forests-independent-complete-api-v1",subject:subject.pin,own,called,
  standard_library:["List.all_eq_true","List.all_append","Bool.and_eq_true","Bool.false_or","of_decide_eq_true","Nat.lt_succ_of_le","omega"]};
 const comparison={schema:"p196-guarded-triple-forests-independent-full-comparison-v1",source:subject.pin,
  checks,api,argument:{
   certificate:"Every source and both finite inlets retain the complete gate/partial-edge/target-guard implication.",
   actual_witness:"The actual suffix-normalization carry supplies the finite inlet, the physical edge, and the source gate simultaneously.",
   projections:"Both shorter destinations are trims of the same actual output. Actual target length and natural subtraction justify both take identities.",
   cases:"The Boolean three-way alternative is split explicitly and each successful containment is converted by forest_contains_mem.",
   scope:"capsB, the three allowed offsets, s≤52, 0<k≤width, actual membership, actual gate, actual guard, and finite certificate are all retained.",
   limitation:"This is a generic conditional transport. It establishes no selected-root membership, finite negative certificate, or compiled outcome."
  },status:"SOURCE_MATH_API_REVIEW_PASS_NO_NATIVE_INVOCATION",native_invocations:0,query_invocations:0};
 return {api,graph,comparison,checks:checks.length};
}
