function checkNative36AuthorityStringRepair(I,H){
 const checks=[],ck=(name,v)=>checks.push({name,ok:v===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 for(const [k,w] of Object.entries(I.records))eq("whole."+k,H.textPin(w.full_utf8),w.pin);
 const r=I.records,old=r.old_builder.full_utf8,fresh=r.builder.full_utf8,a=r.old_block.full_utf8,b=r.block.full_utf8,c=r.controller.full_utf8;
 const oldLines=old.split("\n"),newLines=fresh.split("\n");
 eq("builder.line_count",oldLines.length,newLines.length);
 const bd=oldLines.flatMap((v,i)=>v===newLines[i]?[]:[{line:i+1,before:v,after:newLines[i]}]);
 eq("builder.exact_one_changed_line",bd.length,1);eq("builder.changed_line",bd[0].line,4);
 const addition='if(typeof x==="string")return "json.loads("+JSON.stringify(s)+")";';
 eq("builder.only_added_string_branch",fresh.replace(addition,""),old);
 ck("builder.retains_JSON_serialization",fresh.includes("const s=JSON.stringify(x);"));
 ck("builder.retains_raw_triple_quote_guard",fresh.includes("if(s.includes('"+'"""'+"'))throw Error("+JSON.stringify("Unsafe JSON text")+");"));
 ck("builder.validator_call_literal",fresh.includes('const v=validateNative34Authority(d,H);if(v.findings.length)throw Error("Actual34 authority not closed");'));
 const aa=a.split("\n"),bb=b.split("\n");
 eq("block.same_line_count",aa.length,bb.length);
 const delta=aa.flatMap((v,i)=>v===bb[i]?[]:[{line:i+1,before:v,after:bb[i]}]);
 eq("block.only_three_changed_lines",delta.length,3);eq("block.changed_lines",delta.map(x=>x.line),[111,112,113]);
 const rat=JSON.parse(r.ratification.full_utf8);
 const keys=["original196","unrestricted_all_N_DFA","closed_routes"];
 const j=x=>{const s=JSON.stringify(x);if(s.includes('"""'))throw Error("Unsafe JSON text");if(typeof x==="string")return "json.loads("+JSON.stringify(s)+")";return 'json.loads(r"""'+s+'""")';};
 const oldj=x=>'json.loads(r"""'+JSON.stringify(x)+'""")';
 for(let i=0;i<keys.length;i++){
  const key=keys[i],v=rat[key],line=delta[i];
  ck("field."+key+".actual_string",typeof v==="string");ck("field."+key+".ASCII_actual_value",/^[\x20-\x7e]*$/.test(v));
  ck("field."+key+".old_expression",line.before.includes(oldj(v)));
  ck("field."+key+".new_expression",line.after.includes(j(v)));
  eq("field."+key+".only_expression",line.after.replace(j(v),oldj(v)),line.before);
  const quoted=j(v).slice("json.loads(".length,-1);
  const decodedJSON=JSON.parse(quoted);
  eq("field."+key+".Python_literal_compatible_JSON_text",decodedJSON,JSON.stringify(v));
  eq("field."+key+".JSON_value",JSON.parse(decodedJSON),v);
  ck("field."+key+".no_four_quote_boundary",!j(v).includes('""""'));
 }
 let recovered=b;for(let i=0;i<keys.length;i++)recovered=recovered.replace(j(rat[keys[i]]),oldj(rat[keys[i]]));
 eq("block.entire_reverse_string_delta",recovered,a);
 const beforeObjects=[...a.matchAll(/json\.loads\(r"""([\s\S]*?)"""\)/g)].filter(m=>!m[1].startsWith('"')).map(m=>m[0]);
 const afterObjects=[...b.matchAll(/json\.loads\(r"""([\s\S]*?)"""\)/g)].map(m=>m[0]);
 eq("block.all_nonstring_serializations_literal",afterObjects,beforeObjects);
 ck("block.outer_prior192_native34_literal",b.includes('{"prior192":providers33["binary_full_readback"],"native34":adoption34["binary_full_readback"]}'));
 const peer=JSON.parse(r.prior_peer.full_utf8);
 eq("prior.peer.status",peer.status,"CLOSED_STATIC_AUTHORITY_COMPONENT_REVIEW");
 eq("prior.peer.findings",peer.findings,[]);eq("prior.peer.builder",peer.subject.builder,r.old_builder.pin);eq("prior.peer.block",peer.subject.emitted_block,r.old_block.pin);
 ck("controller.corrected_block_literal",c.includes(b));eq("controller.corrected_block_once",c.split(b).length-1,1);
 const pre=c.indexOf('prior_manifest34 = json.loads(get_blob(m["baseline"]["native34_original_manifest"]))');
 ck("controller.original34_manifest_preloaded",pre>=0&&pre<c.indexOf(b));
 const inv=JSON.parse(r.inverse.full_utf8);
 eq("controller.inverse.before_hash",H.textPin(inv.before_utf8),inv.before);
 eq("controller.inverse.after_hash",H.textPin(inv.after_utf8),inv.after);
 eq("controller.inverse.current_whole",inv.after_utf8,c);eq("controller.inverse.current_pin",inv.after,r.controller.pin);
 let f=inv.before_utf8;
 for(const [i,e] of inv.ordered_edits.entries()){eq("controller.edit."+i+".before",f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 eq("controller.inverse.actual_forward",f,c);
 let z=inv.after_utf8;
 for(const [i,e] of [...inv.ordered_edits].reverse().entries()){eq("controller.reverse."+i+".after",z.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);z=z.slice(0,e.at_utf16)+e.before+z.slice(e.at_utf16+e.after.length);}
 eq("controller.inverse.actual_reverse",z,inv.before_utf8);
 eq("controller.first_edit_old_block",inv.ordered_edits[0].before,a);eq("controller.first_edit_current_block",inv.ordered_edits[0].after,b);
 const zero=JSON.parse(r.zero35.full_utf8);
 eq("zero35.status",zero.status,"ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY");
 eq("zero35.source_type_provider",[zero.counts.source_compiler_invocations,zero.counts.imported_type_compiler_invocations,zero.counts.provider_restore_invocations],[0,0,0]);
 eq("zero35.admissions_consumed",[zero.counts.admitted_sources,zero.counts.consumed_sources],[0,0]);
 ck("controller.zero35_exact_literal",c.includes(JSON.stringify(r.zero35.full_utf8.trim()))||c.includes(JSON.stringify(JSON.stringify(zero))));
 ck("no_actual_Python_or_controller_evaluation",I.execution.actual_python_invocations===0&&I.execution.native_invocations===0&&I.execution.original_endpoint_requests===0);
 return {schema:"P196_NATIVE36_AUTHORITY_STRING_REPAIR_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),scope:"Pure static string-encoding delta and complete immutable inverse; no Python parse or controller execution.",execution:I.execution};
}