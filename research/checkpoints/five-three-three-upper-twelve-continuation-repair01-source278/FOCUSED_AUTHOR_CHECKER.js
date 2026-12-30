function checkSource278Repair(x) {
 const rows=[],check=(id,ok,detail)=>rows.push({id,pass:!!ok,detail});
 const d=JSON.parse(x.delta.body),prior=x.prior.body,current=x.current.body;
 check("exact_original_source",x.prior.pin.git_blob_sha1==="452cd3ba40990bfd8c3921214d62d99426fc3a42","Actual rejected source");
 check("complete_original_log",x.log.pin.bytes===24655&&x.log.pin.sha256==="b9d2ed69e12b62dd6dbdbb8d9ea5b6f72bce9bbf6fcac69bd2ab849e39f0b1b8"&&x.log.whole_readback,"Complete original log, not the15918-byte excerpt");
 check("exact_six_current_spans",d.edits.length===6,"Five finite helper endings and one public local-alias normalization");
 let f=prior;
 for(const e of d.edits){check("unique_preimage_"+e.id,f.split(e.before).length===2,"Exact measured preimage");f=f.replace(e.before,e.after);}
 check("whole_source_forward",f===current,"Full current source");
 let b=current;
 for(const e of [...d.edits].reverse()){check("unique_inverse_"+e.id,b.split(e.after).length===2,"Exact successor");b=b.replace(e.after,e.before);}
 check("whole_source_inverse",b===prior,"Entire rejected source recovered");
 const decls=s=>{const a=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];return a.map((m,i)=>{const stop=i+1<a.length?a[i+1].index:s.indexOf("\n#check",m.index),body=s.slice(m.index,stop<0?s.length:stop);return{name:m[1],body,header:body.slice(0,body.indexOf(":="))};});};
 const a=decls(prior),c=decls(current);
 check("all_36_headers_exact",a.length===36&&c.length===36&&a.every((z,i)=>z.name===c[i].name&&z.header===c[i].header),"No changed input, result or definition");
 const changed=a.filter((z,i)=>z.body!==c[i].body).map(z=>z.name);
 check("only_six_measured_declarations",JSON.stringify(changed)===JSON.stringify(d.edits.map(e=>e.declaration)),changed);
 const last=d.edits[5];
 check("public_proof_only_one_alias",c.at(-1).body.replace(last.after,last.before)===a.at(-1).body,"Original22/whole273/SAME finish public proof differs only at the measured Lower emission");
 check("all_other_30_declarations_exact",a.filter(z=>!changed.includes(z.name)).length===30&&a.filter(z=>!changed.includes(z.name)).every(z=>z.body===c.find(y=>y.name===z.name).body),"Includes the entire result definition");
 check("imports_options_queries_exact",JSON.stringify(prior.split("\n").filter(l=>/^(import |open |namespace |set_option |#check |#print |end )/.test(l)))===JSON.stringify(current.split("\n").filter(l=>/^(import |open |namespace |set_option |#check |#print |end )/.test(l))),"No dependency/resource/query change");
 check("full_literal_audit_exact",x.audit.pin.git_blob_sha1==="fa901200f47b532b69268357504d9babf5cb7488"&&x.audit.pin.bytes===52476&&x.audit.pin.sha256==="42337b7dd0ff552896074ba050bc285a128e0690b074597e4a3f0a75b4456e72"&&x.audit.whole_readback,"Whole original22 literal audit reused");
 for(const e of d.edits.slice(0,5)){
  check("only_kernel_decide_fallback_"+e.id,e.before.replace("at * <;> omega","at * <;> first | omega | decide")===e.after,"Original finite substitutions and omega remain exact");
 }
 check("exact_local_lower_emission",last.after.includes("have emission : U k+1=2 := lower.2")&&last.after.includes("simpa only [uTwelve] using emission"),"Typed definitional local k before the existing U k=12 rewrite");
 const headers=[...x.log.body.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(m=>({line:Number(m[1]),column:Number(m[2])}));
 const sites=[...new Set(headers.map(h=>h.line))].sort((a,b)=>a-b),counts=headers.reduce((r,h)=>(r[h.line]=(r[h.line]||0)+1,r),{});
 check("complete_error_site_coverage",JSON.stringify(sites)===JSON.stringify(d.edits.map(e=>e.original_line).sort((a,b)=>a-b)),{error_count:headers.length,unique_lines:sites});
 check("all_67_errors_accounted",headers.length===67&&d.edits.every(e=>counts[e.original_line]===e.actual_error_count),counts);
 check("exact_66_closed_case_diagnostics",(x.log.body.match(/error: omega could not prove the goal:/g)||[]).length===66,"No unexamined later diagnostic sites");
 check("one_alias_diagnostic",x.log.body.includes("U (j + 1) + 1 = 2 : Prop")&&x.log.body.includes("12 + 1 = 2 : Prop"),"Complete observed Lower branch type mismatch");
 check("no_new_oracle_or_placeholder",!d.edits.some(e=>/native_decide|\bsorry\b|\badmit\b|\baxiom\b/.test(e.after)),"Kernel decide only; no new axiom or native computation");
 check("no_extra_case_enumeration",d.edits.slice(0,5).every(e=>e.before.split("rcases ").length===e.after.split("rcases ").length),"Original finite cases retained; old scalar DATA suite not rerun");
 check("current_source_delta_whole_read",x.current.whole_readback&&x.delta.whole_readback,"Exact current immutable source and inverse read back in full");
 return {schema:"source278repair01-focused-author-comparisons-v1",rows,total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,original_log_error_headers:headers,old_source_suites:0,old_scalar_suites:0,native_executions:0,provider_executions:0};
}
