function finish286CurrentJoins(I,H,R){
 const rows=[],add=(id,ok,detail)=>rows.push({id,pass:!!ok,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const T=I.types.json,D=T.definitions,OLD=I.oldTypes.json.definitions,src=I.source.text,aud=I.audit.text;
 const core=d=>({params:d.params,ast:d.ast});
 const common=["Matched","Admissible","LowerMismatch","UpperMismatch","LowerFourMatchedExit","BaseOneElevenNineContinuation","BaseOneMatchedOneNextPorts","BaseOneFifteenNextPorts","FiveNonzeroScalarPorts","BaseOneFiveNonzeroNextPorts"];
 for(const n of common)add("retained_definition_"+n,eq(core(D[n]),core(OLD[n])),{retained_type_binding:I.oldTypes.pin.git_blob_sha1});
 for(const n of T.new_definition_names)add("current_definition_"+n,eq(core(D[n]),core(R.defFrom(src,n))),{});
 add("actual_parent279_definition",eq(core(D.FiveFifteenSmallReturn),core(R.defFrom(I.parent279.text,"FiveFifteenSmallReturn"))),{});
 add("actual_parent284_definition",eq(core(D.FiveFifteenEndpointExclusions),core(R.defFrom(I.parent284Current.text,"FiveFifteenEndpointExclusions"))),{});
 const p=R.declaration(src,"same_selected_five_fifteen_three_fifteen_finite_return"),l=R.declaration(aud,"literal_same_selected_five_fifteen_three_fifteen_finite_return");
 const normalize=R.normalizer(D);
 add("complete_17_definition_result_equals_literal",eq(normalize(p.resultAst),normalize(l.resultAst)),{definition_count:Object.keys(D).length});
 add("complete22_header_count",p.groups.length===22&&l.groups.length===22,{});
 add("current_reader_exact",T.reader.text===I.reader.text&&H.fingerprint(T.reader.text).git_blob_sha1===I.reader.pin.git_blob_sha1,{});
 add("type_input_source_pin",T.source.git_blob_sha1===I.source.pin.git_blob_sha1,{});
 add("type_input_audit_pin",T.full_literal_audit.git_blob_sha1===I.audit.pin.git_blob_sha1,{});
 const old=R.declaration(I.parent284Original.text,"same_selected_five_fifteen_endpoint_exclusions"),now=R.declaration(I.parent284Current.text,"same_selected_five_fifteen_endpoint_exclusions");
 add("latest_parent_repair02_header_exact",old.header===now.header,{current_source:I.parent284Current.pin.git_blob_sha1,current_source_peer:I.parent284Peer.pin.git_blob_sha1});
 add("latest_parent_repair02_full_audit_exact",I.parent284Peer.json.full_literal_audit.git_blob_sha1==="a4301b6cb2ee391f35a266ab8f0669580ef90626",{});
 add("parent_current_still_native_pending",I.parent284Peer.json.decision.native_admission===null&&I.addendum.json.current_parent_admission===null,{});
 add("parent_failure_addendum_preserves_candidate",I.addendum.json.source286.git_blob_sha1===I.source.pin.git_blob_sha1&&I.addendum.json.full_literal_audit286.git_blob_sha1===I.audit.pin.git_blob_sha1&&I.addendum.json.source286_candidate_changed===false,{});
 for(const f of I.carrier.json.files)add("whole_current_carrier_"+f.path,eq(H.fingerprint(f.text),f.pin),{});
 add("complete_author_carrier_count",I.carrier.json.files.length===12&&I.descriptor.json.current_counts.own_bodies===12,{});
 add("author_descriptor_exact_source_audit",I.descriptor.json.source.git_blob_sha1===I.source.pin.git_blob_sha1&&I.descriptor.json.full_literal_audit.git_blob_sha1===I.audit.pin.git_blob_sha1,{});
 add("retained92_report_exact_and_no_rerun",I.retained.json.count===92&&I.retained.json.passed===92&&I.retained.json.failed===0,{reexecuted:false});
 return{schema:"P196_SOURCE286_INDEPENDENT_FINAL_TYPE_AND_PACKET_JOINS_V1",reviewer:951,rows,count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),retained_prior_current_comparisons:92,retained_prior_suite_executed_again:false,author_suite_executed:false,old_suite_executed:false,native_executed:false};
}