function extractOwnDeclarations(text, module, path, integrity) {
  const starts = [...text.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b/gm)];
  const records = [];
  for (let i=0;i<starts.length;i++) {
    const m=starts[i], start=m.index;
    let end=i+1<starts.length?starts[i+1].index:text.length;
    const region=text.slice(start,end);
    const stop=region.search(/\n(?:#print axioms |end W20ScalarT240\.|\/--)/);
    if(stop>=0)end=start+stop;
    while(end>start&&/\s/.test(text[end-1]))end--;
    const full=text.slice(start,end);
    let sepStart;
    if(/^(?:private\s+)?(?:theorem|lemma)\b/.test(full))sepStart=full.indexOf(" := by");
    else sepStart=full.indexOf(" :=");
    if(sepStart<0)throw Error("No unambiguous declaration separator: "+m[1]);
    const type=full.slice(0,sepStart);
    const separator=" := ";
    let bodyStart=sepStart+4;
    if(full[bodyStart]===" ")bodyStart++;
    let actualSeparator=full.slice(sepStart,bodyStart);
    const body=full.slice(bodyStart);
    if(type+actualSeparator+body!==full)throw Error("Declaration reconstruction failure");
    records.push({
      name:m[1],qualified_name:module.replace(/^P196\./,"").replace(/(?:Data|Support|Finite53_56|Finite57_60|Finite61_64|Finite65_68|Actual)$/,"")+"."+m[1],
      source_file:path,source_pin:integrity.pin(text),
      start_utf8:integrity.utf8(text.slice(0,start)).length,
      end_utf8:integrity.utf8(text.slice(0,end)).length,
      type,separator:actualSeparator,body,full,
      full_pin:integrity.pin(full),type_pin:integrity.pin(type),body_pin:integrity.pin(body)
    });
  }
  return records;
}
