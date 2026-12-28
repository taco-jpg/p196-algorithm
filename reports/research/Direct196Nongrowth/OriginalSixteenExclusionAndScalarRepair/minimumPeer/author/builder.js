function build(I) {
  if(I.schema!=="root370-reflected-ends-minimum-input-v1")throw Error("schema");
  if(I.arguments.length!==15)throw Error("full15");
  if(!I.source.includes("namespace "+I.module)||!I.audit.includes("import "+I.module))throw Error("module");
  return {source:I.source,audit:I.audit};
}
