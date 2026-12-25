function projectSavedFifthInputs(original20, refinement) {
  if (original20.join_pairs !== 20 || original20.links.length !== 20)
    throw new Error("expected-original20");
  if (refinement.retained_paths !== 268 || refinement.accepted.length !== 268)
    throw new Error("expected-saved268");
  if (refinement.clock !== "010100100")
    throw new Error("original-clock-mismatch");
  return refinement.accepted.map((saved, savedIndex) => {
    const link = original20.links[saved.link_index];
    if (!link || saved.fourths.length !== 10 || saved.higher_cuts.length !== 9)
      throw new Error("saved-record-shape");
    const triples = link.earlier_rows.concat(link.future_rows.slice(1));
    const stages = link.earlier_stages.concat(link.future_stages);
    if (triples.length !== 10 || stages.length !== 9)
      throw new Error("saved-link-shape");
    if (JSON.stringify(link.earlier_rows[3]) !== JSON.stringify(link.future_rows[0]))
      throw new Error("saved-middle-row-mismatch");
    if (stages.map(s => s.clock).join("") !== "010100100")
      throw new Error("saved-stage-clock-mismatch");
    const low3 = stages.map(s => s.low[3]);
    return {
      saved_index: savedIndex,
      original_link_index: saved.link_index,
      original_earlier_index: link.earlier_index,
      original_future_index: link.future_index,
      rows4: triples.map((row, t) => row.concat(saved.fourths[t])),
      fourths: saved.fourths.slice(),
      high4: saved.higher_cuts.slice(),
      low3,
      low4: low3.map((v, t) => Math.floor((saved.fourths[t] + v) / 10))
    };
  });
}
