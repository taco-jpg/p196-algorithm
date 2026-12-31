function reviewGuard25Delivery(i,H){
 const c=[],eq=(l,a,b)=>c.push({label:l,pass:H.equal(a,b)}),ck=(l,p)=>c.push({label:l,pass:!!p}),P=k=>JSON.parse(i[k].raw),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const api=P("author_api"),index=P("author_index"),it=P("current_interface"),m=P("manifest"),map=P("author_map"),append=P("author_append"),hand=P("author_handoff");
 for(const [k,v] of Object.entries(i))if(v?.pin&&typeof v.raw==="string")eq("delivery input "+k,H.textPin(v.raw),v.pin);
 eq("API subject",api.subject,it.primary);eq("API interface",api.interface,i.current_interface.pin);
 for(const k of ["parent","whole_inverses","components","counts","root_freeze_fields"])eq("API interface "+k,api[k],it[k]);
 eq("API provider anchor",api.provider_anchor,m.guard23_snapshot);eq("API current24",api.latest_consumption_snapshot,m.guard24_consumption_snapshot);
 eq("API context",api.context,m.current_consumption_context);eq("API context count",api.excluded_count,932);
 for(const [k,field] of [["source_bundle","source_bundle"],["public_types","public_types"],["graph","current_dependency_bindings"]])eq("API intake "+k,api.intake[k],m[field]);
 eq("API targets",api.intake.targets,m.build_order);eq("API reviews",api.intake.source_reviews,m.source_reviews);
 eq("metadata qualification pin",pin(api.intake.current_source0_metadata_qualification),i.metadata_qualification.pin);
 eq("metadata peer pin",pin(api.intake.current_source0_metadata_peer),i.metadata_peer.pin);
 for(const k of ["all_six_uninvoked_targets_literal","all_six_bundle_rows_literal","all_78_other_type_rows_literal"])eq("API retained "+k,api.intake[k],true);
 eq("result contract",api.result_contract,it.actual_result_contract);
 eq("full function count",api.whole_function_contracts.length,25);
 for(const row of api.whole_function_contracts){
  const text=i.controller.raw.slice(row.start_utf16,row.end_utf16);
  eq("whole function hash "+row.name,H.textPin(text),row.whole_span);
  ck("whole function name "+row.name,text.startsWith("def "+row.name+"("));
  const changed=["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"].includes(row.name);
  eq("whole function mode "+row.name,row.mode,changed?"EXACT_CURRENT_COMPONENT_DELTA":"LITERAL_EXECUTED_GUARD24_BODY");
 }
 eq("index API",index.api,i.author_api.pin);eq("index interface",index.interface,i.current_interface.pin);
 for(const k of ["controller","manifest","selection","authority","workflow"])eq("index primary "+k,index[k],it.primary[k]);
 eq("index count",index.counts,m.counts);eq("handoff primary",hand.primary,it.primary);eq("handoff count",hand.counts,m.counts);
 for(const [k,name] of [["index","author_index"],["api","author_api"],["map","author_map"],["interface","current_interface"]])eq("handoff "+k,pin(hand[k]),i[name].pin);
 eq("map declared paths",map.files.length,map.counts.paths);eq("map append base",pin(append.base_map),i.author_map.pin);
 const rows=map.files.concat(append.files);eq("complete path count",rows.length,54);eq("append total",append.total_paths,54);
 eq("unique paths",new Set(rows.map(r=>r.path)).size,54);
 ck("no activation authored",rows.every(r=>!r.path.endsWith("/ACTIVATE.json")));
 for(const row of rows){const r=i.delivery.find(r=>r.path===row.path);ck("delivery exists "+row.path,!!r);if(r)eq("whole delivery identity "+row.path,r.pin,pin(row));}
 const history=P("interface_correction"),old=P("interface"),current=JSON.parse(JSON.stringify(old));
 for(const f of history.fields){let x=current;for(const k of f.path.slice(0,-1))x=x[k];const key=f.path.at(-1);if("before" in f)eq("interface old field "+f.path.join("."),x[key],f.before);else ck("interface inserted field absent "+key,!(key in x));x[key]=f.after;}
 eq("only declared interface summary correction",JSON.stringify(current,null,2)+"\n",i.current_interface.raw);
 const failures=c.filter(x=>!x.pass);return{schema:"P196_GUARD25_DISTINCT_FINAL_DELIVERY_CHECKS_V1",comparisons:c.length,findings:failures.length,checks:c,failures};
}