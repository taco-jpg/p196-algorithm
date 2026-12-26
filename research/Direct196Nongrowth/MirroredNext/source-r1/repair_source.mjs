export function repair(source) {
  const before = "    have hOldThree : a k=3 := by\n      simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious\n";
  const after = "    have hOldThree : a k=3 := by\n      change a k=3+9*gamma at hAPrevious\n      simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious\n";
  if (source.split(before).length !== 2) throw new Error("Expected one exact original repair site");
  const result = source.replace(before, after);
  if (result.replace(after, before) !== source) throw new Error("Reverse patch differs");
  return result;
}
