function buildNative41SelectionBlock(fixed,fixedPin,qualificationPin) {
 const J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";
 const targets=fixed.subjects.map(t=>({index:t.index,module:t.module,relative_source:t.module.replaceAll(".","/")+".lean",source:t.source,role:"new_guard_source",imports:t.imports,audits:t.ordered_audits,namespace:t.module,api:t.API,peer:t.peer,public_type_audit:{module:t.module,source:t.driver,relative_source:t.module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:t.public_type_count,structure_field_count:0,audits:t.ordered_audits},evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:["subject","full_source_utf8"],api_driver_text_path:["subject","full_driver_utf8"],api_ordered_audits_path:["ordered_axiom_audits"],peer_status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",peer_findings_check:{path:["findings"],expected:[]},peer_identity_layout:"SUBJECT"}));
 const counts={copied_providers:211,copied_object_bytes:120604416,new_sources:6,source_bytes:98195,drivers:6,driver_bytes:13666,public_types:19,ordered_audits:19};
 return [
 '    # Six fresh source/type/API/peer tuples under actual211/current1158.',
 '    fresh_targets41 = '+J(targets),
 '    current_consumption41 = json.loads(get_blob(m["baseline"]["current1158"]))',
 '    require(m["build_order"] == fresh_targets41 and m["counts"] == EXPECTED_COUNTS == '+J(counts)+',',
 '        "Exact fixed six fresh source and complete public-type targets")',
 '    require(CURRENT_CONSUMED_COUNT == 1158 and current_consumption41["count"] == 1158 and',
 '        m["current_consumption"] == {"authority":m["baseline"]["current1158"],"count":1158,"excluded_source_ids":current_consumption41["excluded_source_ids"]} and',
 '        all(t["source"]["git_blob"] not in current_consumption41["excluded_source_ids"] for t in fresh_targets41),',
 '        "Current1158 exclusions remain exact and every selected source is fresh")',
 '    require(len(providers) == 211 and sum(p["object"]["bytes"] for p in providers) == 120604416 and',
 '        m["current_parent_qualification"] == '+J(qualificationPin)+' and',
 '        m["current_source_metadata_adjuncts"] == '+J([qualificationPin,fixedPin])+',',
 '        "Actual211 existing objects and exact current supplier qualification are retained")',
 ''
 ].join("\n");
}