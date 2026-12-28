(function build(I,H) {
  if(I.schema!=="p196-earlier-sole-child-rank-build-input-v1")throw Error("input schema");
  for(const [name,f] of Object.entries(I.files)){
    const p=H.textPin(f.raw);
    if(!["bytes","sha256","git_blob"].every(k=>p[k]===f.pin[k]))throw Error("input pin "+name);
  }
  const d=I.files[I.transport.role].raw;
  if(d.indexOf(I.transport.first)!==I.transport.start ||
     d.indexOf(I.transport.after,I.transport.start)!==I.transport.end)throw Error("transport span");
  const f=I.fragments;
  const source=f.prefix+f.header+f.before+d.slice(I.transport.start,I.transport.end)+f.after;
  const audit=f.auditPrefix+f.header.replace(/^theorem\s+\S+/,"example")+f.auditSuffix;
  return {source,audit,source_pin:H.textPin(source),audit_pin:H.textPin(audit),
    construction:{source_edits:0,builds:1,native:0,host:0,
      copied_transport:{source:I.files.transportDonor.pin.git_blob,start:I.transport.start,end:I.transport.end,
        pin:H.textPin(d.slice(I.transport.start,I.transport.end))}}};
})
