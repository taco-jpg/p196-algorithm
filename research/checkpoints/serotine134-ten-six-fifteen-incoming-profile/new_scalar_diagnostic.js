function runNewScalarDiagnostic() {
  let assignments = 0;
  const antecedents = [];
  const failures = [];
  for (let x = 0; x <= 18; x++) {
    for (let h = 0; h <= 1; h++) {
      assignments++;
      if (Math.floor((x + h) / 10) === 1 && x % 10 === 6) {
        const row = {x, h, quotient: Math.floor((x + h) / 10), remainder: x % 10, conclusion_x_equals_16: x === 16};
        antecedents.push(row);
        if (x !== 16) failures.push(row);
      }
    }
  }
  return {
    schema: "p196-r134-ten-six-fifteen-new-scalar-diagnostic-v1",
    lemma: "growing_six_after_nine",
    domain: {x: [0,18], h: [0,1]},
    executed_assignments: assignments,
    antecedent_count: antecedents.length,
    antecedents,
    failures,
    failure_count: failures.length,
    old_diagnostics_reexecuted: false,
    lean_or_native_execution: false,
    status: failures.length === 0 ? "BOUNDED_NEW_SCALAR_PASS_NOT_A_PROOF" : "BOUNDED_NEW_SCALAR_FAIL"
  };
}
