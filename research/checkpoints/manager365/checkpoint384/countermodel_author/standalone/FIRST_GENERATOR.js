function generate(I,H,P) {
  const own=I.OWN, used=I.USED;
  const module=I.MODULE;
  const custom={
    carry: `example (q : Nat → Nat) :
    DecimalDigits.carry q 0 = 0 ∧
      ∀ i, DecimalDigits.carry q (i + 1) = (q i + DecimalDigits.carry q i) / 10 := by
  constructor
  · rfl
  · intro i
    rfl`,
    value: `example (d : Nat → Nat) :
    DecimalDigits.value d 0 = 0 ∧
      ∀ L, DecimalDigits.value d (L + 1) =
        DecimalDigits.value d L + d L * 10 ^ L := by
  constructor
  · rfl
  · intro L
    rfl`,
    reverseFuel: `example :
    (∀ n acc, Lychrel196.reverseFuel 0 n acc = acc) ∧
    (∀ fuel n acc, Lychrel196.reverseFuel (fuel + 1) n acc =
      if n = 0 then acc else
        Lychrel196.reverseFuel fuel (n / 10) (10 * acc + n % 10)) := by
  constructor
  · intro n acc
    rfl
  · intro fuel n acc
    rfl`,
    orbit: `example (n : Nat) :
    Lychrel196.orbit n 0 = n ∧
      ∀ k, Lychrel196.orbit n (k + 1) =
        Lychrel196.step (Lychrel196.orbit n k) := by
  constructor
  · rfl
  · intro k
    rfl`,
    digitSum: `example (n : Nat) :
    DecimalMass.digitSum n =
      (if h : n = 0 then 0 else n % 10 + DecimalMass.digitSum (n / 10)) := by
  rw [DecimalMass.digitSum]`,
    SameIncomingDigits: `example (w z : Nat → Nat) (K R : Nat)
    (width : nextWidth (columnSum w K) K = R)
    (columns : ∀ i, i < R → nextColumns (columnSum w K) K i = columnSum z R i)
    (carry_bounds : ∀ i, i ≤ K → carry (columnSum w K) i ≤ 1)
    (digits :
      (carry (columnSum w K) K = 0 ∧ R = K ∧
        ∀ i, i < K → output (columnSum w K) i = z i) ∨
      (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
        ∀ i, i < K + 1 → extended (columnSum w K) K i = z i)) :
    Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R := by
  exact ⟨width, columns, carry_bounds, digits⟩`
  };
  function block(d) {
    const assertion=custom[d.name] && d.owner.git_blob !== I.SOURCE.git_blob
      ? custom[d.name] : P.publicExample(d);
    return "namespace "+d.namespace+"\n\n"+d.opens.join("\n")+"\n\n"+
      assertion+"\n\n#print axioms "+d.qualified+"\n\nend "+d.namespace+"\n";
  }
  const head="import "+module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n";
  const publicAudit=head+own.map(block).join("\n");
  const fullImports=[module,...Object.values(I.OWNERS).map(o=>o.module)];
  const fullHead=[...new Set(fullImports)].map(m=>"import "+m).join("\n")+
    "\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+
    "/- Compact scope: own declarations plus the 51 explicitly retained direct/obstruction contracts.\n"+
    "No ancestor full-audit concatenation or compilation claim. -/\n\n";
  const fullAudit=fullHead+[...used,...own].map(block).join("\n");
  return {publicAudit,fullAudit};
}