/* Fixed160 source-text custody utility. Not a project runtime helper; no Lean evaluation. */
function deriveFixedNext029248(childTemplate, facadeTemplate, inverses, textPin) {
  if (inverses.template_derivatives.length !== 160) throw Error("fixed160");
  const out = [];
  for (const item of inverses.template_derivatives) {
    let text = item.template_role === "ACCEPTED32_CHILD" ? childTemplate : facadeTemplate;
    if (textPin(text).git_blob !== item.original.git_blob) throw Error("template");
    for (const group of item.groups) {
      if (!group.before || text.split(group.before).length - 1 !== group.occurrences ||
          textPin(text).git_blob !== group.before_pin.git_blob) throw Error("literal preimage");
      text = text.split(group.before).join(group.after);
      if (textPin(text).git_blob !== group.after_pin.git_blob) throw Error("literal image");
    }
    if (textPin(text).git_blob !== item.derived.git_blob) throw Error("derived");
    out.push({ module: item.module, text, pin: textPin(text) });
  }
  if (!out[0].module.endsWith("Source029248Count000032") ||
      !out[159].module.endsWith("Source033216Count000128")) throw Error("fixed endpoints");
  return out;
}
