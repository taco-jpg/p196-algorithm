function inspectSeventhPorts(I) {
  const checks = [];
  const add = (id, pass) => checks.push({id, pass: Boolean(pass)});
  const trim = s => s.trim(), norm = s => s.replace(/\s+/g, "");
  const source = I.source, old = I.prior, full = I.full, imported = I.imported;
  const oldName = "actual_one_seven_seven_eight_nine_growing_history";
  const name = "actual_one_seven_seven_eight_nine_seventh_history";
  const boundName = "actual_one_seven_seven_eight_nine_twelve_seventh_le_nine";
  const pred = "OneSevenSevenEightNineSeventhHistoryAt";
  const space = "Direct196Overflow.BOneSevenSevenEightNineSeventhPorts";
  function header(s,n) {
    const begin = s.indexOf("theorem " + n);
    const end = s.indexOf(":= by", begin);
    if (begin < 0 || end < 0) throw Error("missing theorem " + n);
    return s.slice(begin,end);
  }
  const oldHead = header(old,oldName);
  const oldBody = trim(oldHead.slice(oldHead.indexOf("\n    1≤v")));
  const defStart = source.indexOf("def " + pred);
  const bodyStart = source.indexOf(": Prop :=\n", defStart) + ": Prop :=\n".length;
  const bodyEnd = source.indexOf("\ntheorem ", bodyStart);
  const body = trim(source.slice(bodyStart,bodyEnd));
  const marker = "\n      ∧ (v=12 → 14≤n";
  const addedStart = body.indexOf(marker);
  add("literal_entire_old_result_retained", addedStart >= 0 && body.slice(0,addedStart) === oldBody);
  add("new_conclusion_is_conditional", body.slice(addedStart).startsWith(marker));
  add("original_same_witness_binders", (body.match(/∃ e K p a r s z k,/g)||[]).length === 1);
  add("new_b_is_only_added_existential", (body.match(/∃/g)||[]).length === 2 && body.includes("∃ b, b<2"));
  const params = h => h.slice(h.indexOf("\n"),h.lastIndexOf(" :\n"));
  add("literal_original_caller_parameters", params(header(source,name)) === params(oldHead));
  const got = source.match(/obtain ⟨lower,([\s\S]*?),edge⟩ :=/);
  const ret = source.match(/refine ⟨lower,([\s\S]*?),edge,\?_⟩/);
  add("original_tuple_fields_literal_same_order", got && ret && got[1] === ret[1]);
  add("imports_only_width_and_Lean", JSON.stringify(Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1])) ===
      JSON.stringify(["Lean","P196.Direct196Overflow.BOneSevenSevenEightNineTwelveWidth"]));
  add("same_current_width_call", source.includes(
      "actual_one_seven_seven_eight_nine_twelve_width t n d room can head12"));
  add("same_physical_far7", source.includes("let b := carry q (K-7)") &&
      source.includes("have high6 : carry q (K-6)=1 := far6.trans k1"));
  add("folded_reverse_exact_index", source.includes("folded_carry_transition q K 6") &&
      source.includes("show K-1-6=K-7 by omega,high6"));
  add("raw_tail_same_source_start1_length6", source.includes(
      "actual_overflowTail q K 1 6 ad (by decide) (by omega) one"));
  add("cut7_from_supplier", source.includes(
      "reuse17789SeventhTen[growing_next_cut] q K 6\n    (carry q 7) b ((q 6+b)%10) ad (by omega) one rfl rfl rfl"));
  add("neutral9_retained", body.includes("(columnSum e K 6=9 → b=1"));
  add("center_uses_admissible_evenness", source.includes(
      "have even := ad.2.2.2.2 6 (by omega) (by omega)") &&
      source.includes("rw [show K-7=6 by omega,low6]"));
  add("seventh_bound_projection_field6", source.includes(
      "exact (seventh rfl).2.2.2.2.2.1"));
  const appended = body.slice(addedStart + "\n      ∧ (v=12 → ".length);
  const leading = appended.slice(0,appended.indexOf("wordPrefix (columnSum e K) 7="));
  const firstFields = leading.split("∧").map(trim).filter(Boolean);
  add("projection_target_is_current_seventh_bound", firstFields.length === 6 &&
      firstFields[5] === "columnSum d n 6≤9");
  const rawHeader = norm(header(I.actualPrefix,"actual_overflowTail"));
  add("raw_tail_API_signature", rawHeader.includes("(hw:start+n≤L)") &&
      rawHeader.includes("(segmentqstartn)(q(start-1))(DecimalDigits.carryqstart)(DecimalDigits.carryq(L-start+1))"));
  const cutHeader = norm(header(I.ten,"growing_next_cut"));
  add("cut_API_exact_ports_and_true_guard", cutHeader.includes("(room:i<n)") &&
      cutHeader.includes("(high:carryq(n-(i+1))=hi)") &&
      cutHeader.includes("actualStatenq(i+1)=⟨1,lo,hi,Int.ofNatdelay,true⟩"));
  const prints = s => Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
  const expected = [space+"."+name,space+"."+boundName];
  add("full_two_prints", JSON.stringify(prints(full))===JSON.stringify(expected));
  add("imported_two_prints", JSON.stringify(prints(imported))===JSON.stringify(expected));
  const examples = full.split(/^example/gm).slice(1);
  add("full_three_examples", examples.length===3);
  add("full_theorem_types", examples.length===3 &&
      norm(examples[0].slice(0,examples[0].indexOf(":=")))===norm(header(source,name).slice(("theorem "+name).length)) &&
      norm(examples[1].slice(0,examples[1].indexOf(":=")))===norm(header(source,boundName).slice(("theorem "+boundName).length)));
  const eqIndex = full.indexOf(pred+" t n v d =");
  const openIndex = full.indexOf("(",eqIndex);
  const closeIndex = full.indexOf(") := rfl",openIndex);
  add("full_predicate_literal", trim(full.slice(openIndex+1,closeIndex))===body);
  add("source_only_no_admission", source.includes("SOURCE_ONLY_UNCOMPILED") &&
      !/^(?:axiom|opaque|unsafe|partial)\b|\b(?:sorry|admit|native_decide)\b/m.test(source));
  const rows = [];
  for (let x=0;x<=18;x++) for (let b=0;b<2;b++) {
    if (Math.floor((x+b)/10)===1) rows.push({x,b,low7:Math.floor(x/10),current7:x%10});
  }
  const neutral=rows.filter(r=>r.x===9);
  const center=rows.filter(r=>r.b===0&&r.x%2===0);
  add("new_cell_19_rows",rows.length===19);
  add("new_cell_range_and_output",rows.every(r=>r.x>=9&&r.current7<=9));
  add("new_cell_neutral_exact",JSON.stringify(neutral)===JSON.stringify([{x:9,b:1,low7:0,current7:9}]));
  add("new_cell_large_branch",rows.filter(r=>r.x>=10).every(r=>r.low7===1&&r.current7===r.x-10&&r.current7<=8));
  add("new_cell_center_exact",JSON.stringify(center.map(r=>r.x))==="[10,12,14,16,18]" &&
      center.every(r=>r.low7===1&&r.current7<=8));
  return {schema:"p196.seventhports.new-static-and-single-cell-checks.v1",checks,
      passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,
      new_cell:{range:{x:[0,18],b:[0,1]},relation:"floor((x+b)/10)=1",rows,neutral,center},
      scope:"New text/API and one-column arithmetic only; no old model, inverse graph, certificate, Lean parser, or native execution."};
}
