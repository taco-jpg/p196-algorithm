function constructFoundation222Controller(donor,newLoadSpec,newHandoff,specRecord,counts,U){
  const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  let body=donor;const stages=[];
  function edit(label,changes){
    const before=body,spans=[];
    for(const [old_text,new_text,expected]of changes){
      const positions=[];let p=0;
      while((p=body.indexOf(old_text,p))>=0){positions.push(p);p+=old_text.length;}
      if(positions.length!==expected)throw Error(label+": expected "+expected+", got "+positions.length+" for "+old_text.slice(0,80));
      const start=body;body=body.split(old_text).join(new_text);
      spans.push({before_record:id(start),after_record:id(body),positions,old_text,new_text});
    }
    stages.push({label,before:{body:before,record:id(before)},after:{body,record:id(body)},spans});
  }
  edit("replace exact source selection and closed-review validators",[
    [body.slice(body.indexOf("def load_spec():"),body.indexOf("def validate_source_handoff(")),newLoadSpec,1],
    [body.slice(body.indexOf("def validate_source_handoff("),body.indexOf("def check_binding(")),newHandoff,1]
  ]);
  edit("select new scope and isolated component namespace",[
    [body.match(/^SPEC = .+$/m)[0],"SPEC = "+JSON.stringify(specRecord),1],
    [body.match(/^COUNTS = .+$/m)[0],"COUNTS = "+JSON.stringify(counts),1],
    ["Foundation177AndRelaxedWitness","Foundation222",5],
    ["foundation177_relaxed_witness","foundation222",1],
    ["p196_foundation177_relaxed","p196_foundation222",2],
    ["foundation177-relaxed-witness","foundation222",5],
    ["foundation177-relaxed","foundation222",5],
    ["ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_177_RELAXED_WITNESS","ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222",1],
    ["COPY_ONE_FOUNDATION_BUILD_177_AND_RELAXED_WITNESS","COPY_ONE_FOUNDATION_BUILD_222",1],
    ["FOUNDATION177_RELAXED_WITNESS","FOUNDATION222",2],
    ["FOUNDATION177_AND_RELAXED_WITNESS_TWELVE_ENDPOINTS_ACCEPTED","FOUNDATION222_NINE_ENDPOINTS_ACCEPTED",1],
    ["FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE","FAILED_NO_FULL_FOUNDATION222_ACCEPTANCE",1],
    ["Inactive Foundation222; one copied Foundation and six exact fresh triples.","Inactive Foundation222; one copied Foundation and two exact fresh triples.",1]
  ]);
  edit("load only exact222 source authority and full metadata",[
    ['handoff = authorities["authority/foundation177-handoff.original.json"]','handoff = authorities["authority/foundation222-handoff.original.json"]',1],
    ['        witness_index = authorities["authority/relaxed-witness-index.original.json"]',
     '        author_reproduction = authorities["authority/source-author-reproduction.original.json"]\n        peer_reproduction = authorities["authority/source-independent-reproduction.original.json"]\n        peer_report = authorities["authority/source-independent-report.original.json"]',1],
    ["originals = validate_source_handoff(s, handoff, metadata, original_metadata, witness_index)",
     "originals = validate_source_handoff(s, handoff, metadata, original_metadata,\n                                            author_reproduction, peer_reproduction, peer_report)",1],
    ['            require((row["source_axiom_query_status"] == "NOT_QUERIED"\n                     and row["source_axiom_endpoints"] == [] and row["source_query_tokens"] == []\n                     and row["module"] == "P196.Direct196Nongrowth.NongrowingNineColumn")\n                    or (row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"\n                        and row["source_axiom_endpoints"] == row["endpoints"]),\n                    "An empty source query is not a theorem axiom-free claim")',
     '            require(row["source_axiom_query_status"] == "ALL_PUBLIC_ENDPOINTS_QUERIED"\n                    and row["source_axiom_endpoints"] == row["endpoints"]\n                    and len(row["source_query_tokens"]) == len(row["endpoints"]),\n                    "All selected222 endpoints require original source queries")',1]
  ]);
  edit("select strict two-module context and complete six-stage acceptance",[
    ['and len(initial) == 14 and len(self.objects) == 1','and len(initial) == 6 and len(self.objects) == 1',1],
    ['Wrong strict initial1-object/14-file context','Wrong strict initial1-object/6-file context',1],
    ['"new_source_audit_files": 12','"new_source_audit_files": 4',1],
    ['READY_FOR_FIVE177_TRIPLES_THEN_RELAXED_WITNESS','READY_FOR_TWO_FOUNDATION222_TRIPLES',1],
    ['len(self.accepted) == 6 and len(self.objects) == 7 and len(final) == 20','len(self.accepted) == 2 and len(self.objects) == 3 and len(final) == 8',1],
    ['len(self.stage_records) == 18','len(self.stage_records) == 6',1],
    ['Incomplete six-module Foundation177 and relaxed-witness scope','Incomplete two-module Foundation222 scope',1],
    ['"fresh_module_count": 6, "fresh_full_endpoint_count": 12','"fresh_module_count": 2, "fresh_full_endpoint_count": 9',1],
    ['"fresh_explicit_arguments": 177, "fresh_primary_explicit_arguments": 177','"fresh_explicit_arguments": 222, "fresh_primary_explicit_arguments": 222',1],
    ['"fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 12','"fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 9',1],
    ['"fresh_source_compilations": 6, "fresh_same_object_replays": 6','"fresh_source_compilations": 2, "fresh_same_object_replays": 2',1],
    ['"fresh_full_imported_audits": 6','"fresh_full_imported_audits": 2',1],
    ['"final_context_objects": 7, "final_context_files": 20','"final_context_objects": 3, "final_context_files": 8',1],
    ['Only these twelve exact endpoints. The final relaxed witness does not claim actual196 orbit membership or a global P196 conclusion.',
     'Only these nine exact Foundation-only endpoints with all222 explicit arguments. No actual196 or global P196 conclusion is claimed.',1],
    ['len(self.raw_exporter.completed) == 121','len(self.raw_exporter.completed) == 49',1],
    ['Successful native original export is not complete121','Successful native original export is not complete49',1]
  ]);
  return {body,record:id(body),stages};
}