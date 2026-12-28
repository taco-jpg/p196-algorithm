function verifyReviewSerialization(){
 const K="Sparse10805Actual:",H=eval(load("rootHashModuleCode")+";({describe})");
 const review=JSON.parse(load(K+"review_raw")),consumer=JSON.parse(load(K+"consumer_raw"));
 const T=eval("("+load(K+"comparison_common_code")+")")(K+"checks:serialization",{review:H.describe(load(K+"review_raw")),consumer:H.describe(load(K+"consumer_raw"))}),{eq,yes}=T;
 eq("review_json_roundtrip",review,load(K+"review"));eq("consumer_json_roundtrip",consumer,load(K+"consumer"));
 eq("consumer_exact_review_pin",consumer.review,{path:"independent_actual_FULL_review.json",...H.describe(load(K+"review_raw"))});
 for(const[name,expected]of Object.entries(consumer.required_fields)){eq("consumer_required_field:"+name,review[name],expected);eq("consumer_field_type:"+name,review[name]===null?"null":Array.isArray(review[name])?"array":typeof review[name],consumer.field_types[name]);}
 for(const[name,pointer]of Object.entries(consumer.required_downstream_selectors)){eq("downstream_selector:"+name,pointer,"/downstream_sparse_fields/"+name);yes("downstream_current_value:"+name,Object.hasOwn(review.downstream_sparse_fields,name));}
 eq("successful_comparison_accounting",Object.values(review.comparison_counts).reduce((a,b)=>a+b,0),review.current_successful_comparisons);
 eq("source_pointer_uses_verified_snapshot",review.source.actual_snapshot,review.downstream_sparse_fields.target_source_custody);
 eq("object_pointer_uses_verified_custody",review.compiled_object.custody,review.downstream_sparse_fields.target_object_custody);
 eq("complete_context_pair_count",Object.keys(review.complete_closure_pairs).length,23);
 eq("ordered_downstream_axioms",review.downstream_sparse_fields.ordered_axioms,review.ordered_axioms);
 eq("Root_adoption_still_separate",review.canonical_Root_FULL_adoption,null);
 eq("unresolved_findings",review.unresolved_subject_findings,[]);
 eq("reviewer_incidents_resolved",review.reviewer_incidents.map(x=>x.status),["RESOLVED_REVIEWER_ONLY_NO_SUBJECT_CHANGE","RESOLVED_REVIEWER_ONLY_NO_SUBJECT_CHANGE"]);
 return T.finish({scope:"Serialization and current consumer-field binding only; no saved proof or operations comparison replay."});
}
