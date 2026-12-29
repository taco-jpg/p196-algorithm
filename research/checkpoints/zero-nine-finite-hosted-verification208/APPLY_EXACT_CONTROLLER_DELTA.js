function applyExactControllerDelta(baselineRunner, baselineWorkflow, delta) {
  function applyOne(text, operations) {
    let result = text;
    for (const op of operations) {
      if (result.split(op.before).length - 1 !== op.occurrences) throw new Error('forward count: ' + op.id);
      result = result.split(op.before).join(op.after);
    }
    let inverse = result;
    for (const op of operations.slice().reverse()) {
      if (inverse.split(op.after).length - 1 !== op.occurrences) throw new Error('inverse count: ' + op.id);
      inverse = inverse.split(op.after).join(op.before);
    }
    if (inverse !== text) throw new Error('whole inverse mismatch');
    return result;
  }
  return {runner: applyOne(baselineRunner, delta.runner_operations), workflow: applyOne(baselineWorkflow, delta.workflow_operations)};
}
