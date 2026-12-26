export function build(c) {
  const added=c.original_added_conclusion.replace(c.original_new_consequence,"("+c.original_new_consequence+") ∧\n            ("+c.new_consequence+")");
  const expandedAdded=c.original_expanded_added_conclusion.replace(c.original_expanded_new_consequence,"("+c.original_expanded_new_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
  const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )";
  const expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
  const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
  const source=c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+example+"\n#print axioms "+c.endpoint+"\n";
  return {source,audit,goal,expandedGoal,example,added,expandedAdded};
}
