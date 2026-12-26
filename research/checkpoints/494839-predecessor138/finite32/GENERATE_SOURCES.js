function generateIncomingTripleCertificate(input61,output32,H) {
  const files=[];
  const ns="W20ScalarT240.Terminal20IncomingTwoEdgeTripleSupport";
  const stem="P196.W20ScalarT240.";
  const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000\n";
  const tuples=xs=>"[" + xs.map(x=>"("+x.join(",")+")").join(",\n    ") + "]";
  const add=(module,text,role)=>{const path="src/"+module.replaceAll(".","/")+".lean";files.push({module,path,role,text,pin:H.pin(text),status:"NOT_INVOKED"});};
  let defs="import "+stem+"Terminal20IncomingTwoEdgeArithmetic\n\nnamespace "+ns+"\nopen Terminal20IncomingTwoEdgeArithmetic\n"+opts+"\n";
  defs+="/-- The unchanged CP136 literal parameter domain. -/\ndef input61 : List (Nat × Nat × Nat) :=\n  "+tuples(input61)+"\n\n";
  defs+="/-- Stable projection of saved arithmetic-image records, without later-history filtering. -/\ndef output32 : List (Nat × Nat × Nat) :=\n  "+tuples(output32)+"\n\n";
  defs+="def triple (E X Y Z c20 c21 : Nat) : Nat × Nat × Nat :=\n  let q := coordinates E X Y Z c20 c21\n  (q.V,q.K,q.x)\n\n";
  defs+="def pieceClaim (E X Y : Nat) : Prop :=\n  ∀ (Z : Fin 19) (c20 c21 : Fin 2),\n    movingCompatible E X Y Z.val c20.val c21.val →\n    triple E X Y Z.val c20.val c21.val ∈ input61 →\n    triple E X Y Z.val c20.val c21.val ∈ output32\n\n";
  defs+="def rowClaim (E X : Nat) : Prop :=\n  ∀ (Y : Fin 19), pieceClaim E X Y.val\n\nend "+ns+"\n";
  add(stem+"Terminal20IncomingTwoEdgeTripleDefinitions",defs,"literal lists and bounded finite-claim definitions");
  const children=[];
  for(const E of [6,15])for(let X=0;X<19;X++){
    const suffix="E"+String(E).padStart(2,"0")+"X"+String(X).padStart(2,"0");
    const module=stem+"Terminal20IncomingTwoEdgeTriple"+suffix;
    children.push({E,X,suffix,module});
    let text="import "+stem+"Terminal20IncomingTwoEdgeTripleDefinitions\n\nnamespace "+ns+"."+suffix+"\n";
    text+="open Terminal20IncomingTwoEdgeTripleSupport Terminal20IncomingTwoEdgeArithmetic\n"+opts+"\n";
    text+="/-- Closed parts fix E, X and Y; only Z and the two finite carries remain quantified. -/\n";
    for(let Y=0;Y<19;Y++)text+="theorem part"+String(Y).padStart(2,"0")+" : pieceClaim "+E+" "+X+" "+Y+" := by\n  unfold pieceClaim movingCompatible\n  decide +kernel\n\n";
    text+="theorem row : rowClaim "+E+" "+X+" := by\n  unfold rowClaim\n  intro Y\n  have hy := Y.isLt\n  have casesY : "+Array.from({length:19},(_,i)=>"Y.val="+i).join(" ∨ ")+" := by omega\n";
    text+="  rcases casesY with "+Array.from({length:19},(_,i)=>"h"+i).join(" | ")+"\n";
    for(let Y=0;Y<19;Y++)text+="  · simpa only [h"+Y+"] using part"+String(Y).padStart(2,"0")+"\n";
    text+="\n#print axioms row\nend "+ns+"."+suffix+"\n";
    add(module,text,"nineteen closed kernel parts and one exact Fin19 union");
  }
  let aggregate=children.map(x=>"import "+x.module).join("\n")+"\n\nnamespace "+ns+"\nopen Terminal20IncomingTwoEdgeArithmetic\n"+opts+"\n";
  aggregate+="/-- A bounded SAME-coordinate arithmetic input in the retained 61-domain has one of the 32 triples.\nThis is a necessary arithmetic implication, not a cap-existence or later-history assertion. -/\n";
  aggregate+="theorem bounded_triple_mem (E X Y Z c20 c21 : Nat)\n    (hbounded : bounded E X Y Z c20 c21)\n    (hmoving : movingCompatible E X Y Z c20 c21)\n    (hinput : triple E X Y Z c20 c21 ∈ input61) :\n    triple E X Y Z c20 c21 ∈ output32 := by\n";
  aggregate+="  change (E=6 ∨ E=15) ∧ X≤18 ∧ Y≤18 ∧ Z≤18 ∧ c20≤1 ∧ c21≤1 at hbounded\n";
  aggregate+="  rcases hbounded with ⟨hE,hX,hY,hZ,hc20,hc21⟩\n";
  aggregate+="  have casesX : "+Array.from({length:19},(_,i)=>"X="+i).join(" ∨ ")+" := by omega\n";
  aggregate+="  rcases hE with rfl | rfl\n";
  for(const E of [6,15]){
    aggregate+="  · rcases casesX with "+Array.from({length:19},()=>"rfl").join(" | ")+"\n";
    for(let X=0;X<19;X++){
      const suffix="E"+String(E).padStart(2,"0")+"X"+String(X).padStart(2,"0");
      aggregate+="    · exact "+suffix+".row ⟨Y,by omega⟩ ⟨Z,by omega⟩\n        ⟨c20,by omega⟩ ⟨c21,by omega⟩ hmoving hinput\n";
    }
  }
  aggregate+="\n#print axioms bounded_triple_mem\nend "+ns+"\n";
  add(stem+"Terminal20IncomingTwoEdgeTripleSupport",aggregate,"public Nat-bounded aggregate; no new kernel enumeration");
  return {schema:"p196-incoming-triple32-generated-sources-v1",files,counts:{files:files.length,coordinate_rows:children.length,closed_parts:children.length*19,finite_cases_per_part:19*2*2,finite_assignments_covered:2*19*19*19*2*2,aggregate_theorems:children.length+1,axiom_prints:children.length+1},execution:{Lean_invocations:0,scalar_enumerations:0,transition_model_calls:0}};
}