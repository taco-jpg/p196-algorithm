function build(input) {
  if(input.schema!=="p196-incoming-one-seven-third-build-input-v1")throw new Error("input schema");
  const names=["IncomingOneSevenThirdBound.lean","IncomingOneSevenThirdBoundAudit.lean","ActualIncomingOneSevenThirdBound.lean","ActualIncomingOneSevenThirdBoundAudit.lean"];
  const files={};
  for(const name of names){
    const raw=input.files[name];
    if(typeof raw!=="string"||!raw.endsWith("\n"))throw new Error("missing complete file "+name);
    files[name]=raw;
  }
  return {schema:"p196-incoming-one-seven-third-build-result-v1",status:"SOURCE_ONLY_UNCOMPILED",files};
}
