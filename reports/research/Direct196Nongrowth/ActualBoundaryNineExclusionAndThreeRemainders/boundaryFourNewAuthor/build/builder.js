function build(D){
if(D.schema!=="p196-boundary-four-middle-export-build-input-v1")throw Error("schema");
const old=D.owner.source.raw,marker=D.endMarker,index=old.lastIndexOf(marker);
if(index<0||index+marker.length!==old.length)throw Error("owner final namespace");
if(old.includes("theorem numeric_after_two_no_middle_export"))throw Error("export exists");
const owner=old.slice(0,index)+D.ownerInsertion+old.slice(index),audit=D.owner.audit.raw+D.ownerAuditInsertion;
const delta={schema:"p196-boundary-four-middle-export-delta-v1",source:{base:D.owner.source.pin,insertion_utf16:index,inserted:D.ownerInsertion,targetLength:owner.length},audit:{base:D.owner.audit.pin,insertion_utf16:D.owner.audit.raw.length,inserted:D.ownerAuditInsertion,targetLength:audit.length},inverse:"Remove the exact inserted span from each selected string; all old bytes return verbatim.",oldProofsChanged:0,oldPublicTypesChanged:0,oldAuditPrefixChanged:0,newExportFullArity:8,native:0};
return{ownerSource:owner,ownerAudit:audit,source:D.newSource,audit:D.newAudit,delta};}

