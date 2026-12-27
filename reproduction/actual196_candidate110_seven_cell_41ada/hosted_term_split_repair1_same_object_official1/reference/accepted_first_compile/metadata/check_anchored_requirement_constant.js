function checkAnchoredRequirementConstant(raw, expected) {
  const count = raw.split("\n").filter(line => line === expected).length;
  return {name: "anchored_requirement_constant", passed: count === 1, actual: count, expected: 1};
}
return checkAnchoredRequirementConstant;
