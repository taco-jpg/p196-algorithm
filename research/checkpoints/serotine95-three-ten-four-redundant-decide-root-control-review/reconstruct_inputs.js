function reconstructRepairThreeInputs(meta,refs,read) {
  const files={},bindingFiles={};
  for (const [name,ref] of Object.entries(refs.core)) files[name]={content:read(ref),sha:ref.git_blob};
  for (const [name,ref] of Object.entries(refs.binding)) bindingFiles[name]={content:read(ref),sha:ref.git_blob};
  const core={...meta.core,files,generatedPins:JSON.parse(files["preparation/GENERATED_FILE_PINS.json"].content),failedTenSource:read(refs.failed_source)};
  const final={...meta.final,coreFiles:files,bindingFiles,finalReceipt:read(refs.final_receipt)};
  return {core,final};
}
