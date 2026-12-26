export function repairEightOne(original) {
  const old = "    have hA := zero_base_cases (a w) alpha delta beta (carry a (w+1))\n";
  const replacement = "    rw [Nat.zero_add] at hOffset\n    have hA := zero_base_cases (a w) alpha delta beta (carry a (w+1))\n";
  if (original.split(old).length !== 2) throw new Error("Expected one exact original repair site");
  const current = original.replace(old, replacement);
  if (current.replace(replacement, old) !== original) throw new Error("Inverse did not recover exact original bytes");
  return current;
}
