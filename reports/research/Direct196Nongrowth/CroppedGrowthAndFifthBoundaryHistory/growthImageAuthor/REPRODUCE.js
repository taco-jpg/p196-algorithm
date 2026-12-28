function reproduce(coreInputRaw, consumerInputRaw, coreBuilderRaw, consumerBuilderRaw, authorInputRaw, checkerRaw) {
  const C=new Function(coreBuilderRaw+"\n;return build;")()(JSON.parse(coreInputRaw));
  const B=new Function(consumerBuilderRaw+"\n;return build;")()(JSON.parse(consumerInputRaw));
  const A=JSON.parse(authorInputRaw);
  for(const [key,value] of [["core",C.source],["coreAudit",C.audit],["consumer",B.source],["consumerAudit",B.audit]]) {
    if(A.artifacts[key].raw!==value.raw) throw Error("source construction mismatch: "+key);
  }
  return new Function(checkerRaw+"\n;return verify;")()(A);
}
