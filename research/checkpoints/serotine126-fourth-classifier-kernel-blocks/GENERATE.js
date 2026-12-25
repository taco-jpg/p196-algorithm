function generate(oldSource) {
  const start = oldSource.indexOf("/-!\nSymbolic proof repair.");
  const publicStart = oldSource.indexOf("/-- Necessary support for every accepted direct scalar candidate.");
  const proofStart = oldSource.indexOf(" := by\n", publicStart) + 7;
  const proofEnd = oldSource.indexOf("\n#print axioms candidate_support", proofStart);
  if (start < 0 || publicStart < start || proofStart < publicStart || proofEnd < proofStart) throw Error("Unexpected original source shape");
  const blockName = (x, b) => "certificate_x" + String(x).padStart(2, "0") + "_b" + String(b).padStart(2, "0");
  function casesTree(names, indent) {
    let out = "(fun z : Fin 0 => Fin.elim0 z)";
    for (let i = names.length - 1; i >= 0; i--) out = "Fin.cases " + names[i] + "\n" + " ".repeat(indent) + "(" + out + ")";
    return out;
  }
  let middle = `/-!
The original finite domain is certified in independent opaque blocks.
Each closed theorem below reduces exactly sixteen values of the unchanged
candidate program in the kernel. No table of accepted inputs is assumed.
The old symbolic extraction and the old monolithic finite proposition are
not dependencies of this proof.
-/

private def resultSupported (x code : Nat) : Bool :=
  match candidate x code with
  | none => true
  | some u => decide (
      (x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) ∧
      (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9))

private def checkBlock (x base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => resultSupported x (base + n) && checkBlock x base n

private theorem checkBlock_sound (x base : Nat) :
    ∀ n : Nat, checkBlock x base n = true →
      ∀ i : Nat, i < n → resultSupported x (base + i) = true := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    change (resultSupported x (base + n) && checkBlock x base n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · rw [he]
      exact h.1
    · exact ih h.2 i (by omega)

`;
  for (let x = 0; x < 19; x++) {
    middle += "/- Fixed initial coefficient " + x + ": 32 disjoint blocks, 16 codes each. -/\n";
    for (let b = 0; b < 32; b++) {
      middle += "private theorem " + blockName(x, b) + " :\n    checkBlock " + x + " " + (16 * b) + " 16 = true := by\n  decide +kernel\n\n";
    }
    middle += "private theorem row_" + x + " :\n    ∀ block : Fin 32, checkBlock " + x + " (16 * block.val) 16 = true :=\n  ";
    middle += casesTree(Array.from({length:32}, (_, b) => blockName(x,b)), 4) + "\n\n";
  }
  middle += "private theorem all_blocks :\n    ∀ x : Fin 19, ∀ block : Fin 32,\n      checkBlock x.val (16 * block.val) 16 = true :=\n  ";
  middle += casesTree(Array.from({length:19}, (_, x) => "row_" + x), 4) + "\n\n";
  middle += `private theorem code_split (code : Fin 512) :
    code.val / 16 < 32 ∧ code.val % 16 < 16 ∧
      16 * (code.val / 16) + code.val % 16 = code.val := by
  have hcode := code.isLt
  have hmod := Nat.mod_lt code.val (by decide : 0 < 16)
  have hsplit := Nat.mod_add_div code.val 16
  omega

private theorem checked_all (x : Fin 19) (code : Fin 512) :
    resultSupported x.val code.val = true := by
  have hs := code_split code
  have hc := all_blocks x ⟨code.val / 16, hs.1⟩
  have hi := checkBlock_sound x.val (16 * (code.val / 16)) 16 hc
    (code.val % 16) hs.2.1
  rw [hs.2.2] at hi
  exact hi

`;
  const body = `  have hc := checked_all x code
  unfold resultSupported at hc
  rw [h] at hc
  exact of_decide_eq_true hc
`;
  const source = oldSource.slice(0, start) + middle + oldSource.slice(publicStart, proofStart) + body + oldSource.slice(proofEnd);
  return {source, patches:[
    {offset:start, old:oldSource.slice(start, publicStart), replacement:middle},
    {offset:proofStart, old:oldSource.slice(proofStart, proofEnd), replacement:body}
  ], constants:{x_count:19,code_count:512,block_size:16,blocks_per_x:32,closed_certificates:608,certificate_checks:9728}};
}
