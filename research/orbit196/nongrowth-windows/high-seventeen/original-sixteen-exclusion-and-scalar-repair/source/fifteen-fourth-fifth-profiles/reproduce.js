function reproduce(buildInputRaw, authorInputRaw, builderRaw, checkerRaw) {
  const I=JSON.parse(buildInputRaw), A=JSON.parse(authorInputRaw);
  const outputs=new Function(builderRaw+";return build;")()(I);
  for(const k of Object.keys(outputs)) {
    if(outputs[k].raw!==A.outputs[k].raw) throw Error("source build mismatch: "+k);
  }
  return new Function(checkerRaw+";return verify;")()(A);
}
