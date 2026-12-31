function inspectSourceOrder(I) {
  const checks = [];
  const add = (id, pass) => checks.push({ id, pass: Boolean(pass) });
  const trim = x => x.trim();
  const src = I.source, old = I.prior, full = I.full, imported = I.imported, ext = I.external;
  const oldName = "actual_one_seven_seven_eight_nine_growing_history";
  const newName = "actual_one_seven_seven_eight_nine_ordered_history";
  const bitName = "actual_ten_six_one_prefix_bit_order";
  const predName = "OneSevenSevenEightNineOrderedHistoryAt";
  const space = "Direct196Overflow.BOneSevenSevenEightNineSourceOrder";
  function theorem(s, n) {
    const begin = s.indexOf("theorem " + n + "\n");
    const end = s.indexOf(":= by", begin);
    if (begin < 0 || end < 0) throw Error("missing theorem " + n);
    return s.slice(begin, end);
  }
  const oldHeader = theorem(old, oldName);
  const oldResult = trim(oldHeader.slice(oldHeader.indexOf("\n    1≤v")));
  const defStart = src.indexOf("def " + predName + "\n");
  const bodyStart = src.indexOf(": Prop :=\n", defStart) + ": Prop :=\n".length;
  const bodyEnd = src.indexOf("\ntheorem ", bodyStart);
  const body = trim(src.slice(bodyStart, bodyEnd));
  const suffix = "\n      ∧ p+a≤1";
  add("literal_old_result_plus_only_new_conjunct", body === oldResult + suffix);
  add("one_same_existential_binder", (body.match(/∃/g) || []).length === 1 &&
      body.includes("∃ e K p a r s z k,"));
  const takeParams = h => h.slice(h.indexOf("\n"), h.lastIndexOf(" :\n"));
  add("original_caller_parameters_literal", takeParams(theorem(src, newName)) === takeParams(oldHeader));
  const got = src.match(/obtain ⟨lower,([\s\S]*?),edge⟩ :=/);
  const ret = src.match(/exact ⟨lower,([\s\S]*?),edge,ordered⟩/);
  add("same_constructor_fields_in_same_order", got && ret && got[1] === ret[1]);
  add("one_original_core_call", src.split(oldName + " t n v d room can head").length - 1 === 1);
  add("same_source_own_width_and_clock", src.includes(
      "actual_ten_six_one_prefix_bit_order (t-1) K p a e (by omega) pbit abit canE first3"));
  add("source_prefix_projection", src.includes(
      "congrArg (fun xs : List Nat => xs.take 3) source5"));
  add("exact_leading_P196_namespace", src.includes(
      "open _root_.P196.Direct196Nongrowth.Earlier000TenFifteenTenPrefixExcluded"));
  add("external_signature_exact", theorem(ext, "actual_ten_fifteen_ten_impossible").trim() ===
      "theorem actual_ten_fifteen_ten_impossible\n    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 3=[10,15,10]) : False");
  add("same_external_arguments", src.includes(
      "actual_ten_fifteen_ten_impossible t K e room can forbidden"));
  add("binary_contradiction_branch", src.includes("by_cases ordered : p+a≤1") &&
      src.includes("have p1 : p=1 := by omega") &&
      src.includes("have a1 : a=1 := by omega") &&
      src.includes("simpa only [p1,a1,Nat.reduceMul,Nat.reduceAdd] using head"));
  add("two_public_theorems_one_predicate",
      (src.match(/^theorem /gm) || []).length === 2 &&
      (src.match(/^def /gm) || []).length === 1);
  const prints = s => Array.from(s.matchAll(/^#print axioms (.+)$/gm), m => m[1]);
  const expected = [space + "." + bitName, space + "." + newName];
  add("full_two_axiom_prints", JSON.stringify(prints(full)) === JSON.stringify(expected));
  add("imported_two_axiom_prints", JSON.stringify(prints(imported)) === JSON.stringify(expected));
  const examples = full.split(/^example/gm).slice(1);
  add("full_three_examples", examples.length === 3);
  add("full_both_theorem_parameter_lists",
      trim(examples[0].slice(0, examples[0].indexOf(" :="))) ===
        trim(theorem(src, bitName).slice(("theorem " + bitName).length)) &&
      trim(examples[1].slice(0, examples[1].indexOf(" :="))) ===
        trim(theorem(src, newName).slice(("theorem " + newName).length)));
  const eqStart = full.indexOf(" =\n  (", full.indexOf("example (t n v"));
  const eqEnd = full.indexOf(") := rfl", eqStart);
  add("full_predicate_body_literal", trim(full.slice(eqStart + " =\n  (".length, eqEnd)) === body);
  add("source_only_status_explicit", src.includes("SOURCE_ONLY_UNCOMPILED"));
  add("no_admission_or_native_command",
      !/^(?:axiom|opaque|unsafe|partial|noncomputable)\b|\b(?:sorry|admit|native_decide)\b/m.test(src));
  return {
    schema: "p196.sourceorder.static-check-result.v1",
    checks,
    passed: checks.filter(c => c.pass).length,
    failed: checks.filter(c => !c.pass).length,
    scope: "Text and interface checks only; no Lean parser, elaborator, kernel, prior proof, or certificate execution."
  };
}
