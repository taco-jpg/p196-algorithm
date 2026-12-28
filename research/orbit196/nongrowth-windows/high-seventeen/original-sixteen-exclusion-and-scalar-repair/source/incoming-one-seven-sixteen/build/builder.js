function build(input) {
  if(input.schema!=="p196-incoming-one-seven-sixteen-build-input-v1") throw new Error("input schema");
  const names=["IncomingOneSevenSixteen.lean","IncomingOneSevenSixteenAudit.lean","ActualIncomingOneSevenSixteen.lean","ActualIncomingOneSevenSixteenAudit.lean"];
  const result={schema:"p196-incoming-one-seven-sixteen-build-result-v1",status:"SOURCE_ONLY_UNCOMPILED",files:{}};
  for(const name of names) {
    const raw=input.files[name];
    if(typeof raw!=="string"||!raw.endsWith("\n")) throw new Error("missing complete file "+name);
    result.files[name]=raw;
  }
  return result;
}
