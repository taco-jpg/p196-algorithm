function reviewRecoveredOriginalAuditQuery(query,officialReceipt,H) {
  let checks=0;const need=(v,m)=>{checks++;if(!v)throw Error(m);};
  need(query&&typeof query.raw==="string","verbatim recovered UTF-8 query required");
  const actual=H(query.raw);
  need(actual.sha256===query.sha256&&actual.bytes===query.bytes,"retained original query bytes");
  need(query.bytes>0&&query.bytes<=16384,"bounded original query");
  need(officialReceipt.status==="PASS"&&officialReceipt.steps.length===2,"actual official stages required");
  const step=officialReceipt.steps[1];
  need(step.stage==="imported_axiom_audit"&&step.returncode===0,"actual imported audit success");
  const path=step.command[step.command.length-1];
  need(path==="/"+query.original_member,"recovered member is the actual command's source");
  const lines=query.raw.split(/\r?\n/).map(x=>x.trim()).filter(Boolean);
  need(lines.length===2,"one original import and one original query statement only");
  const imported=/^import ([A-Za-z0-9_.]+)$/.exec(lines[0]);
  const printed=/^#print axioms ([A-Za-z0-9_.]+)$/.exec(lines[1]);
  need(imported!==null&&printed!==null,"original audit statement syntax");
  need(imported[1]===officialReceipt.module,"original import is the exact replayed module");
  need(officialReceipt.endpoints.length===1&&printed[1]===officialReceipt.endpoints[0],"one exact original qualified endpoint");
  return {schema:"p196-original-joint-audit-source-content-review-v1",status:"PASS_ORIGINAL_QUERY_MATCHES_EXECUTED_AUDIT_SCOPE",query_sha256:query.sha256,query_bytes:query.bytes,original_member:query.original_member,actual_audit_source_path:path,imported_module:imported[1],ordered_endpoints:[printed[1]],checks,query_reconstructed:false,query_executions_here:0,compiler_calls_here:0,checker_calls_here:0,proof_calls_here:0};
}