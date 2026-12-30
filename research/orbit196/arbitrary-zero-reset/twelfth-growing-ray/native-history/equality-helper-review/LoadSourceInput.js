function loadA0EqualityPeerSourceInput(manifestWrapper,sourceEvents,U){
  const need=(x,m)=>{if(!x)throw Error(m);};
  need(manifestWrapper&&typeof manifestWrapper.body==="string","Complete peer recovery manifest");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(manifestWrapper.body,33554432)),manifestWrapper.record,"Peer manifest");
  const M=JSON.parse(manifestWrapper.body);
  need(M.schema==="p196-a0-exact-equality-peer-input-recovery-v1","Peer recovery schema");
  need(M.author_input.record.computed_git_blob==="81d955a1bf9a7eb872cf6641bf48b07dc0bcde3d","Frozen whole author source input");
  need(sourceEvents.length===80&&M.author_input.ordered_events.length===80,"Complete eighty author source parts");
  let body="",chars=0,bytes=0;
  for(let i=0;i<sourceEvents.length;i++){
    const e=sourceEvents[i];need(e.seq===M.author_input.ordered_events[i]&&e.sender.number===436,"Exact source event order and author");
    const p=JSON.parse(e.payload.text);
    need(p.schema==="p196-a0-equality-helper-serotine-part-v1"&&p.role==="SourceInput.json"&&p.index===i&&p.total===80,"Exact source part role");
    need(p.char_offset===chars&&p.byte_offset===bytes&&p.characters===p.body.length,"Exact source part offsets");
    const r=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(r,p.record,"Source part");
    U.assertIdentity(p.whole_record,M.author_input.record,"Whole source part join");
    body+=p.body;chars+=p.body.length;bytes+=r.bytes;
  }
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),M.author_input.record,"Complete recovered author source input");
  need(chars===M.author_input.characters&&bytes===M.author_input.record.bytes,"Complete source lengths");
  const A=JSON.parse(body),F=JSON.parse(A.inverse.body);
  U.assertIdentity(U.rawIdentity(U.utf8Encode(A.inverse.body,33554432)),A.inverse.record,"Complete embedded inverse");
  const tail=F.input_pairs.find(p=>p.role==="actual-input-last-part-21"),mp=F.input_pairs.find(p=>p.role==="actual-input-manifest");
  need(tail&&mp&&F.prior_failures.length===2,"Complete source transition and two prior failures");
  const value={
    schema:"p196-a0-exact-numeric-equality-independent-source-input-v1",
    utility:A.utility,
    source_pairs:F.source_pairs.map(p=>({role:p.role,before:p.before,after:p.after,spans:p.spans.map(s=>({offset:s.offset,before:s.old,after:s.new}))})),
    failed_actual_history:{first_error:F.prior_failures[0].error,first_intent:F.prior_failures[0].intent,second_error:F.prior_failures[1].error,second_intent:F.prior_failures[1].intent},
    actual_input_transition:{manifest_before:mp.before,manifest_after:mp.after,tail_before:tail.before,tail_after:tail.after},
    author_inverse:A.inverse,caller_review:A.caller_review,original_examples:A.original_examples,
    mathematical_certificate:M.peer_metadata.mathematical_certificate,
    operation_ledger:M.peer_metadata.operation_ledger,
    authorship_disclosure:M.peer_metadata.authorship_disclosure,
    source_recovery:{author_manifest_event:M.author_manifest_event,author_input_record:M.author_input.record,author_source_gate_replayed:false,whole_peer_input_blob_uploaded:false}
  };
  const wholeBody=JSON.stringify(value,null,2)+"\n",record=U.rawIdentity(U.utf8Encode(wholeBody,33554432));
  U.assertIdentity(record,M.assembled_peer_input_record,"Complete assembled peer input");
  return {value,body:wholeBody,record};
}
