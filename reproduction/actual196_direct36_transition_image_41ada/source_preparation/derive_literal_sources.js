function deriveLiteral(name, original, operations, H) {
  let source = original; const changes = [];
  for (const row of operations) {
    const positions = []; let at = 0;
    if (!row.old || row.old === row.new) throw Error("Invalid source edit: " + name);
    while ((at = source.indexOf(row.old, at)) >= 0) { positions.push(at); at += row.old.length; }
    if (positions.length !== row.count) throw Error(name + ": edit count for " + row.label + " is " + positions.length + ", expected " + row.count);
    const before = H(source); source = source.split(row.old).join(row.new);
    changes.push({...row, positions, before_sha256:before.sha256, after_sha256:H(source).sha256});
  }
  let recovered = source;
  for (const row of [...changes].reverse()) {
    for (let i = row.positions.length - 1; i >= 0; --i) {
      const pos = row.positions[i] + i * (row.new.length - row.old.length);
      if (recovered.slice(pos,pos+row.new.length) !== row.new) throw Error("Inverse segment mismatch: "+name+"/"+row.label);
      recovered = recovered.slice(0,pos) + row.old + recovered.slice(pos+row.new.length);
    }
    if (H(recovered).sha256 !== row.before_sha256) throw Error("Inverse hash mismatch: "+name+"/"+row.label);
  }
  if (recovered !== original) throw Error("Full inverse mismatch: "+name);
  return {source, derivation:{name,parent:H(original),derived:H(source),operation_count:changes.length,replacement_count:changes.reduce((s,r)=>s+r.count,0),full_inverse_pass:true,edits:changes}};
}
