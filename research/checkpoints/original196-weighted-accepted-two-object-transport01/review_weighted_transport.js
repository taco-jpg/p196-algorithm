function reviewWeightedObjectTransport(x,identity) {
 const prior=Function(x.pattern_checker+";return reviewObjectTransport;")()(x,identity);
 const extra=[],ok=(label,v)=>{extra.push({label,passed:!!v});if(!v)throw Error(label);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const m=x.manifest,r=x.receipt;
 let f=x.basis_script;
 for(const d of x.delta.spans){ok("unique forward "+d.constant,f.split(d.before).length===2);f=f.replace(d.before,d.after);}
 ok("exact forward controller",f===x.script);
 let z=x.script;
 for(const d of [...x.delta.spans].reverse()){ok("unique inverse "+d.constant,z.split(d.after).length===2);z=z.replace(d.after,d.before);}
 ok("exact inverse controller",z===x.basis_script);
 const body=s=>s.slice(s.indexOf("class Stop(Exception):"));
 ok("all executable functions and main literal",body(x.script)===body(x.basis_script));
 const defs=s=>[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)].map(v=>v[1]);
 ok("all top-level declarations literal",eq(defs(x.script),defs(x.basis_script)));
 ok("hard limits literal",eq(m.limits,x.basis_manifest.limits));
 ok("artifact metadata matches original adoption",x.adoption.results.some(v=>eq(v.receipt,m.original_receipt)&&eq(v.compile_carrier,r.compile_carrier)));
 ok("no second object selection",m.object.git_blob===r.object.git_blob&&m.allowed_members.filter(n=>n.endsWith(".olean")).length===1);
 ok("current original job pinned",x.adoption.job_id===164638862245&&x.adoption.run_id===53166572244&&x.adoption.attempt===1);
 ok("canonical object member",m.object_member==="object/"+r.module.split(".").join("/")+".olean");
 ok("canonical source member",m.allowed_members.includes("source/"+r.module.split(".").join("/")+".lean"));
 ok("actual archive packer unchanged",x.preserve_compile_stage===x.basis_package_assembly);
 ok("old namespace absent from current script",!x.script.includes(x.basis_manifest.prefix));
 ok("old namespace absent from current workflow",!x.workflow.includes(x.basis_manifest.prefix));
 ok("renderer only BASE changed",x.renderer.slice(x.renderer.indexOf("  const stable"))===x.basis_renderer.slice(x.basis_renderer.indexOf("  const stable")));
 ok("bounded emitted chunks exact",x.expected_chunks===Math.ceil(r.object.bytes/m.limits.chunk_bytes)&&x.expected_last_chunk===r.object.bytes-(x.expected_chunks-1)*m.limits.chunk_bytes);
 ok("all source stages remain consumed",r.invocations===1&&x.adoption.results.find(v=>eq(v.receipt,m.original_receipt)).invocations===1);
 return {schema:"WEIGHTED_ACCEPTED_OBJECT_TRANSPORT_STATIC_REVIEW_V1",status:"ALL_PASS",basis_pattern_result:prior,extra_checks:extra,check_count:prior.check_count+extra.length,top_level_declarations:defs(x.script),constant_spans:x.delta.spans.length,chunk_count:x.expected_chunks,last_chunk_bytes:x.expected_last_chunk,typed_negative_fixtures:prior.typed_negative_fixtures,signed_redirect_fixtures:prior.signed_redirect_fixtures,native_transport_executions:0,binary_payloads_acquired:0,original_proof_log_endpoint_reads:0,qualification:"Pure JavaScript static original metadata, exact constant-only reconstruction, reused guards and synthetic typed/URL fixtures. Root distinct review and actual activation are still pending."};
}