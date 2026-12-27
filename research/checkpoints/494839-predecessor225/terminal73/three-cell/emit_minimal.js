function emitTerminal73Minimal(result) {
 if(result.status!=="COMPLETE"||result.roots.length!==38||result.layers.at(-1).phase!==83)throw Error("RETAINED_SCOPE");
 const lit=x=>"["+x.join(",")+"]",lists=xs=>"["+xs.map(lit).join(",")+"]";
 const chunk=xs=>{const out=[];for(let i=0;i<xs.length;i+=16)out.push(xs.slice(i,i+16));return out;};
 const join=xs=>xs.length===0?"[]":xs.length===1?xs[0]:"("+xs[0]+" ++ "+join(xs.slice(1))+")";
 const dead=new Set(result.root_summaries.filter(r=>r.status==="DEAD").map(r=>r.root_id));
 const nodeById=new Map(result.nodes.map(n=>[n.id,n])),bindings=[],partsByPhase={};
 let text="import P196.W20ScalarT240.LatePrefixTransport\n\nnamespace W20ScalarT240.Terminal73ThreeCell\nopen ExceptionalPrefix LatePrefixTransport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000\n\n";
 text+="def source73 : List (List Nat) :=\n  "+lists(result.roots.map(r=>r.prefix))+"\n\n";
 text+="def surviving73 : List (List Nat) :=\n  "+lists(result.root_summaries.filter(r=>r.status==="SURVIVING").map(r=>r.prefix))+"\n\n";
 for(let s=73;s<=77;s++){
  const ids=result.layers.find(x=>x.phase===s).nodes.filter(id=>nodeById.get(id).roots.some(r=>dead.has(r)));
  const chunks=chunk(ids),names=[];
  chunks.forEach((ids,k)=>{const name="dead"+s+"_"+String(k).padStart(3,"0");names.push(name);
   text+="def "+name+" : List (List Nat) :=\n  "+lists(ids.map(id=>nodeById.get(id).prefix))+"\n\n";
   bindings.push({name,phase:s,node_ids:ids,rows:ids.map(id=>nodeById.get(id).prefix),
    source_edge_ids:result.edges.filter(e=>ids.includes(e.source)).map(e=>e.id)});
  });
  partsByPhase[s]=names;
  text+="def dead"+s+" : List (List Nat) :=\n  "+join(names)+"\n\n";
 }
 if(partsByPhase[77].length!==0)throw Error("NOT_EMPTY77");
 text+=`def nextPrefix (s : Nat) (q : List Nat) (c : Nat) : List Nat :=
  (partialRaw s q c).drop (advance s)

def stepClaim (s : Nat) (srcs dsts : List (List Nat)) : Prop :=
  ∀ c : Fin 2, srcs.all (fun q => decide (
    partialEdgeB s q (nextPrefix s q c.val) c.val = true →
    headGuard (s+1) (nextPrefix s q c.val) = true →
    nextPrefix s q c.val ∈ dsts)) = true

`;
 for(let s=73;s<=76;s++){
  const names=partsByPhase[s],pnames=[];
  names.forEach((name,k)=>{const pn="deadPart"+s+"_"+String(k).padStart(3,"0");pnames.push(pn);
   text+="theorem "+pn+" : stepClaim "+s+" "+name+" dead"+(s+1)+" := by\n  unfold stepClaim\n  decide +kernel\n\n";
  });
  const tuple=pnames.map(x=>x+" c").reduceRight((a,x)=>a?"⟨"+x+", "+a+"⟩":x,"");
  text+="theorem deadStep"+s+" : stepClaim "+s+" dead"+s+" dead"+(s+1)+" := by\n  intro c\n  simpa only [dead"+s+", List.all_append, Bool.and_eq_true, and_assoc] using\n    "+tuple+"\n\n";
 }
 text+=`theorem bounded_third_mem : ∀ x : Fin 19,
    [11,12,x.val] ∈ source73 ∧ [11,17,x.val] ∈ source73 := by
  decide +kernel

theorem initial_partition (q : List Nat) (h : q ∈ source73) :
    q ∈ dead73 ∨ q ∈ surviving73 := by
  have finite : source73.all (fun q => decide
      (q ∈ dead73 ∨ q ∈ surviving73)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp finite q h)

theorem surviving_bounds (q : List Nat) (h : q ∈ surviving73) :
    q.getD 0 0 = 11 ∧
      ((q.getD 1 0 = 12 ∧ 11 ≤ q.getD 2 0 ∧ q.getD 2 0 ≤ 18) ∨
       (q.getD 1 0 = 17 ∧ q.getD 2 0 ∈ [1,2,3,5,6,7,8])) := by
  have finite : surviving73.all (fun q => decide
      (q.getD 0 0 = 11 ∧
        ((q.getD 1 0 = 12 ∧ 11 ≤ q.getD 2 0 ∧ q.getD 2 0 ≤ 18) ∨
         (q.getD 1 0 = 17 ∧ q.getD 2 0 ∈ [1,2,3,5,6,7,8])))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp finite q h)

theorem dead77_empty : dead77 = [] := rfl

#print axioms deadStep73
#print axioms deadStep74
#print axioms deadStep75
#print axioms deadStep76
#print axioms bounded_third_mem
#print axioms initial_partition
#print axioms surviving_bounds
#print axioms dead77_empty
end W20ScalarT240.Terminal73ThreeCell
`;
 return {text,bindings,partsByPhase,counts:{dead_roots:dead.size,survivors:result.root_summaries.filter(r=>r.status==="SURVIVING").length,finite_parts:bindings.length,source_rows:bindings.reduce((s,b)=>s+b.rows.length,0),saved_bit_records:bindings.reduce((s,b)=>s+b.source_edge_ids.length,0)}};
}
