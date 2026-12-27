function parseReceiverLog(log, expected) {
  const req=(v,m)=>{if(!v)throw Error(m);};
  req(typeof log==="string"&&log.length>0,"Complete decoded original log required");
  function rows(marker){return log.split(/\r?\n/).filter(l=>l.includes(marker)).map(l=>JSON.parse(l.slice(l.indexOf(marker)+marker.length)));}
  const finals=rows("R95_RECEIVE6_RESULT "),groups=rows("R95_RECEIVE6_GROUP_RESULT ");
  req(finals.length===1&&groups.length===2,"Exact result marker counts");
  const r=finals[0],sha=v=>typeof v==="string"&&/^[0-9a-f]{40}$/.test(v);
  req(r.status==="CLOSED_VERIFIED_PUBLISHED","Successful closed receiver status");
  req(sha(r.final_commit)&&sha(r.tree),"Actual final commit and tree required");
  req(r.original_requests===2&&r.native_processes===0&&r.ref_mutations===0,"Exact data-only action counts");
  req(r.batch_origin.commit===r.final_commit&&r.batch_origin.path===expected.output_prefix+"/VERIFIED_BATCH.json","Exact batch origin");
  req(Number.isSafeInteger(r.batch_origin.bytes)&&r.batch_origin.bytes>0&&/^[0-9a-f]{64}$/.test(r.batch_origin.sha256)&&sha(r.batch_origin.git_blob),"Complete batch pin");
  req(JSON.stringify(r.groups)===JSON.stringify(groups),"Final and intermediate groups identical");
  req(r.groups.length===expected.cases.length,"Exact case count");
  for(let i=0;i<groups.length;i++){
    const g=groups[i],e=expected.cases[i],o=g.descriptor_origin;
    req(g.case_id===e.case_id&&JSON.stringify(g.module_order)===JSON.stringify(e.modules),"Exact case/module order");
    req(sha(g.data_core_commit)&&sha(o.commit)&&o.path===e.output_prefix+"/VERIFIED_ORIGINALS.json","Actual group origin");
    req(Number.isSafeInteger(o.bytes)&&o.bytes>0&&/^[0-9a-f]{64}$/.test(o.sha256)&&sha(o.git_blob),"Complete descriptor pin");
  }
  return {schema:"p196-root95-receiver6-terminal-intake-v1",status:"EXACT_SUCCESS_MARKERS",result:r,terminal_identity:expected.terminal_identity,producing_original_reacquisitions:0,ordinary_descriptor_readback_pending:true,p196:"UNDECIDED"};
}
