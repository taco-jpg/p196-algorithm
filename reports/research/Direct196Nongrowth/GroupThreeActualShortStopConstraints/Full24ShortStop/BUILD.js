function buildNineStop(input){
const out=new Function(input.sharedBuilder+"return buildActualPortModule;")()(input);
const {H}=new Function(input.engine+input.parser+"return {H};")();
let audit=input.expandedAuditParent;
for(const e of input.auditEdits){if(audit.split(e.before).length-1!==e.count)throw Error("audit edit cardinality");audit=audit.split(e.before).join(e.after);}
let inverse=audit;for(const e of [...input.auditEdits].reverse())inverse=inverse.split(e.after).join(e.before);
if(inverse!==input.expandedAuditParent)throw Error("expanded audit inverse");
const metadata=JSON.parse(out.metadata);metadata.audit=H.textPin(audit);metadata.expanded_audit_parent=H.textPin(input.expandedAuditParent);metadata.expanded_audit_inverse_exact=true;
return {source:out.source,audit,metadata:JSON.stringify(metadata,null,2)+"\n"};
}