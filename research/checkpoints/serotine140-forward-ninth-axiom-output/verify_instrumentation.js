function verifyForwardNinthInstrumentation(before, after, audit, endpoint) {
  const insertion = "\n#print axioms " + endpoint + "\n";
  const checks = {
    sole_append_forward: after === before + insertion,
    sole_append_inverse: after.slice(0, -insertion.length) === before,
    original_prefix_exact: after.slice(0, before.length) === before,
    original_print_absent: !/^#print axioms /m.test(before),
    source_print_exact: JSON.stringify(after.match(/^#print axioms (.+)$/gm)) === JSON.stringify(["#print axioms " + endpoint]),
    audit_print_exact: JSON.stringify(audit.match(/^#print axioms (.+)$/gm)) === JSON.stringify(["#print axioms " + endpoint])
  };
  if (!Object.values(checks).every(Boolean)) throw new Error("Instrumentation mismatch");
  return checks;
}
