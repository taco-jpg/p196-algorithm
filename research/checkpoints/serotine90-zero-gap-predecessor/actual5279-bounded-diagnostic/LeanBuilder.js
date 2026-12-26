function buildBounded5279Lean(result) {
  if(result.match_found || result.transitions_executed!==2500 ||
     result.exact_orbit_values.length!==2501) throw Error("Unexpected recorded experiment");
  const ns="P196.Actual196NongrowthAdjacency.ZeroGapActual5279BoundedDiagnostic";
  let out="import P196.Foundations.LychrelDigitSums\n\n";
  out+="/-! SOURCE_ONLY_COMPUTATION_PENDING.\n";
  out+="This diagnostic requests ordinary kernel checking of the recorded 2500-transition\n";
  out+="decimal196 experiment. It does not assert unbounded absence or a later palindrome.\n";
  out+="The 100 adjacent blocks use the existing Foundation orbit and orbit_add theorem.\n";
  out+="No Lean execution or resource-fit claim accompanies this source. -/\n\n";
  out+="namespace "+ns+"\n\nopen Lychrel196 DecimalDigits\n\n";
  out+="set_option autoImplicit false\nset_option Elab.async false\n";
  out+="set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  out+="def PairedPrefix5279 (n : Nat) : Prop :=\n";
  out+="  let W := DecimalQuantitativeMass.decimalLength n\n";
  out+="  let d := fun i : Nat => (n / 10^i) % 10\n";
  out+="  4 ≤ W ∧ columnSum d W 0 = 5 ∧ columnSum d W 1 = 2 ∧\n";
  out+="    columnSum d W 2 = 7 ∧ columnSum d W 3 = 9\n\n";
  out+="instance (n : Nat) : Decidable (PairedPrefix5279 n) := by\n";
  out+="  unfold PairedPrefix5279\n  infer_instance\n\n";
  for(let b=0;b<100;b++){
    const t=25*b, tag=String(b).padStart(3,"0");
    out+="private theorem checked_block_"+tag+" :\n";
    out+="    orbit "+result.exact_orbit_values[t]+" 25 =\n";
    out+="      "+result.exact_orbit_values[t+25]+" ∧\n";
    out+="    (∀ j : Fin 25, 92 ≤ "+t+" + j.val →\n";
    out+="      ¬ PairedPrefix5279 (orbit "+result.exact_orbit_values[t]+" j.val)) := by\n";
    out+="  decide\n\n";
  }
  out+="private theorem time_000 : orbit 196 0 = 196 := rfl\n\n";
  for(let b=1;b<=100;b++){
    const t=25*b, prev=t-25, tag=String(b).padStart(3,"0"),ptag=String(b-1).padStart(3,"0");
    out+="private theorem time_"+tag+" :\n";
    out+="    orbit 196 "+t+" = "+result.exact_orbit_values[t]+" := by\n";
    out+="  change orbit 196 ("+prev+" + 25) = _\n";
    out+="  rw [LychrelCertificates.orbit_add, time_"+ptag+"]\n";
    out+="  exact checked_block_"+ptag+".1\n\n";
  }
  const header="theorem orbit196_prefix5279_absent_in_recorded_interval\n"+
    "    (k : Nat) (hLower : 92 ≤ k) (hUpper : k < 2500) :\n"+
    "    ¬ PairedPrefix5279 (orbit 196 k)";
  out+=header+" := by\n";
  function branch(lo,hi,indent) {
    if(hi-lo===1) {
      const t=25*lo,tag=String(lo).padStart(3,"0");
      if(t+25<=92)return indent+"omega\n";
      return indent+"have hIndex : k = "+t+" + (k-"+t+") := by omega\n"+
        indent+"have hValue : orbit 196 k =\n"+
        indent+"    orbit "+result.exact_orbit_values[t]+" (k-"+t+") := by\n"+
        indent+"  calc\n"+
        indent+"    orbit 196 k = orbit 196 ("+t+" + (k-"+t+")) := congrArg (orbit 196) hIndex\n"+
        indent+"    _ = orbit (orbit 196 "+t+") (k-"+t+") :=\n"+
        indent+"      LychrelCertificates.orbit_add 196 "+t+" (k-"+t+")\n"+
        indent+"    _ = orbit "+result.exact_orbit_values[t]+" (k-"+t+") := by rw [time_"+tag+"]\n"+
        indent+"rw [hValue]\n"+
        indent+"exact checked_block_"+tag+".2 ⟨k-"+t+", by omega⟩ (by omega)\n";
    }
    const mid=Math.floor((lo+hi)/2),label="hSplit"+(25*mid);
    return indent+"by_cases "+label+" : k < "+(25*mid)+"\n"+
      indent+"· "+branch(lo,mid,indent+"  ").trimStart()+
      indent+"· "+branch(mid,hi,indent+"  ").trimStart();
  }
  out+=branch(0,100,"  ")+"\n";
  out+="theorem orbit196_2500_exact :\n    orbit 196 2500 =\n      "+result.exact_orbit_values[2500]+" := by\n";
  out+="  exact time_100\n\n";
  out+="#print axioms orbit196_prefix5279_absent_in_recorded_interval\n";
  out+="#print axioms orbit196_2500_exact\n\nend "+ns+"\n";
  return {module:ns,source:out,main_header:header,blocks:100,block_length:25};
}
