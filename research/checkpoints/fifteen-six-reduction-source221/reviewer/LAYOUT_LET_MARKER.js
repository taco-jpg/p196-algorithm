function markLayoutLets(raw) {
  return raw.split("\n").map(line=>{
    if(!/\blet\s+[\p{L}_][\p{L}\p{N}_']*\s*:=/u.test(line))return line;
    if(/;\s*$/.test(line))return line;
    if(/(?:[:=+]|→|∧)\s*$/.test(line))throw Error("Unsupported multiline let RHS in current type");
    return line+";";
  }).join("\n");
}
