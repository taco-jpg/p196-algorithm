function checkFrontierNative47Controls(I,H){
 const C=[],ck=(name,ok)=>C.push({name,ok:!!ok}),eq=(name,a,b)=>ck(name,H.equal(a,b)),D=I.documents;
 for(const[k,w]of Object.entries(D))eq("Whole document "+k,H.textPin(w.raw),w.pin);
 const M=JSON.parse(D.manifest.raw),O=JSON.parse(D.prior_manifest.raw),V=JSON.parse(D.controller_inverse.raw),R=JSON.parse(D.routing_inverse.raw),P=JSON.parse(D.providers.raw),U=JSON.parse(D.current.raw),Q=JSON.parse(D.supplier.raw),F=JSON.parse(D.fixed_targets.raw).build_order,A=JSON.parse(D.authority_baseline.raw),HP=JSON.parse(D.historical_preparation.raw),PR=JSON.parse(D.parent_peer.raw);
 eq("Controller inverse before",V.before,D.prior_controller.pin);eq("Controller inverse after",V.after,D.controller.pin);eq("Controller inverse manifest",V.manifest,D.manifest.pin);ck("Exactly sixteen controller regions",V.regions.length===16);
 let x=D.prior_controller.raw;
 for(const[i,r]of V.regions.entries()){ck("Forward controller region "+i,x.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}
 ck("Whole controller forward inverse",x===D.controller.raw);
 for(let i=V.regions.length-1;i>=0;i--){const r=V.regions[i];ck("Reverse controller region "+i,x.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);x=x.slice(0,r.start_utf16)+r.before+x.slice(r.start_utf16+r.after.length);}
 ck("Whole controller reverse inverse",x===D.prior_controller.raw);
 const functions=raw=>{const a=[...raw.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return Object.fromEntries(a.map((q,i)=>[q[1],raw.slice(q.index,i+1<a.length?a[i+1].index:raw.length)]));};
 const before=functions(D.prior_controller.raw),after=functions(D.controller.raw);eq("Same controller function names",Object.keys(after),Object.keys(before));
 for(const n of Object.keys(before)){if(n==="validate_inputs")continue;let want=before[n];if(["write_api","activation_guard","main","preserve_current_evidence"].includes(n))want=want.replace(/native46(?![0-9])/g,"native47").replace(/NATIVE46(?![0-9])/g,"NATIVE47");if(n==="restore_qualified")want=want.replace("COPIED_ACTUAL225_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL229_EXISTING_SCOPE_NO_REEXECUTION");ck("Exact generic or namespace-only function "+n,after[n]===want);}
 const tail=s=>s.slice(s.lastIndexOf("    available ="));ck("Complete generic source/type/API intake tail literal",tail(before.validate_inputs)===tail(after.validate_inputs));
 const region=V.regions.find(r=>r.name==="preload original46 and freeze historical selection then add actual229");
 eq("Whole historical preparation controller",HP.retained_controller,D.prior_controller.pin);eq("Whole historical preparation manifest",HP.retained_manifest,D.prior_manifest.pin);eq("Historical complete original span",H.textPin(region.before),HP.before_span.pin);eq("Historical original exact offsets",D.prior_controller.raw.slice(HP.before_span.offset,HP.before_span.end),region.before);
 let hist=region.before;ck("Eleven historical selection references",HP.inverse_regions.length===11);
 for(const[i,r]of HP.inverse_regions.entries()){ck("Historical forward region "+i,hist.slice(r.offset,r.offset+r.before.length)===r.before);hist=hist.slice(0,r.offset)+r.after+hist.slice(r.offset+r.before.length);}
 eq("Prepared historical span literal",hist,HP.prepared_utf8);eq("Prepared historical span identity",H.textPin(hist),HP.prepared_pin);
 eq("Whole historical plus three current blocks",region.after,HP.preload_utf8+HP.prepared_utf8+D.authority_block.raw+D.physical_block.raw+D.selection_block.raw);
 eq("Whole current authority block",V.authority_block,D.authority_block.pin);eq("Whole current physical block",V.physical_block,D.physical_block.pin);eq("Whole current selection block",V.selection_block,D.selection_block.pin);
 ck("Original46 preloaded before historical current use",D.controller.raw.indexOf(HP.preload_utf8)<D.controller.raw.indexOf(HP.prepared_utf8));
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation","controller_syntax_preflight"])eq("Retained complete manifest field "+k,M[k],O[k]);
 for(const[k,v]of Object.entries(O.baseline))eq("Retained historical baseline "+k,M.baseline[k],v);
 for(const[k,v]of Object.entries(A))eq("Exact current authority baseline "+k,M.baseline[k],v);
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])eq("Frozen original46 "+field,M["historical_native46_"+suffix],O[field]);
 eq("Manifest exact current counts",M.counts,{copied_providers:229,copied_object_bytes:132088400,new_sources:10,source_bytes:59115,drivers:10,driver_bytes:15167,public_types:24,ordered_audits:24});
 eq("Exact ten target rows",M.build_order,F);eq("Exact current1183 authority",M.current_consumption.authority,D.current.pin);eq("Exact current exclusions",M.current_consumption.excluded_source_ids,U.excluded_source_ids);
 ck("Exactly1183 distinct exclusions",U.count===1183&&U.excluded_source_ids.length===1183&&new Set(U.excluded_source_ids).size===1183);
 ck("229 exact accepted provider objects",P.providers.length===229&&P.providers.reduce((n,p)=>n+p.object.bytes,0)===132088400);
 eq("Whole current supplier qualification",M.current_parent_qualification,D.supplier.pin);eq("Supplier current authority",Q.authority,I.authority);eq("Parent review exact qualification",PR.subject.qualification,D.supplier.pin);eq("Parent review exact target bindings",PR.subject.target_bindings,D.target_bindings.pin);eq("Parent review exact parent interfaces",PR.subject.parent_interfaces,D.parent_interfaces.pin);eq("Parent review exact frozen targets",PR.subject.fixed_targets,D.fixed_targets.pin);
 ck("Closed current parent review",PR.status==="CLOSED_CURRENT229_PARENT_INTERFACE_REVIEW_PENDING_NATIVE"&&PR.comparisons===2752&&PR.findings.length===0);
 eq("Effective supplier counts",[Q.counts.qualified_references,Q.counts.reviewed_pending_references,Q.counts.unique_qualified_modules],[345,16,51]);
 const available=new Set(P.providers.map(p=>p.module)),excluded=new Set(U.excluded_source_ids),select=(o,p)=>p.reduce((a,k)=>a[k],o);
 for(const[i,t]of F.entries()){
  const z=I.subjects[i],api=JSON.parse(z.API.raw),peer=JSON.parse(z.peer.raw);
  for(const[k,w]of Object.entries(z))eq("Whole selected "+i+" "+k,H.textPin(w.raw),w.pin);
  eq("Selected source "+i,t.source,z.source.pin);eq("Selected driver "+i,t.public_type_audit.source,z.driver.pin);eq("Selected API "+i,t.api,z.API.pin);eq("Selected peer "+i,t.peer,z.peer.pin);
  ck("Fresh exact source role "+i,t.index===i&&t.role==="new_guard_source"&&!excluded.has(t.source.git_blob)&&!available.has(t.module));
  ck("Topological imports "+i,t.imports.every(n=>available.has(n)||M.official_sdk_modules.includes(n)));
  eq("Literal source imports "+i,[...H.maskLean(z.source.raw).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),t.imports);
  eq("Single reviewed source driver import "+i,[...H.maskLean(z.driver.raw).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),[t.module]);
  eq("Whole API source selector "+i,select(api,t.api_source_text_path),z.source.raw);eq("Whole API driver selector "+i,select(api,t.api_driver_text_path),z.driver.raw);
  eq("Whole peer subject "+i,[peer.subject.source,peer.subject.driver,peer.subject.API],[t.source,t.public_type_audit.source,t.api]);eq("Exact peer status "+i,peer.status,t.peer_status);eq("Empty peer findings "+i,select(peer,t.peer_findings_check.path),[]);
  eq("Full public type count "+i,api.public_types.length,t.public_type_audit.public_type_count);eq("Complete audit selector "+i,select(api,t.api_ordered_audits_path),t.audits);eq("Driver audit mapping "+i,M.public_type_audits_by_module[t.module],t.public_type_audit);
  const sa=[...H.maskLean(z.source.raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);eq("Source ordered audit names "+i,sa.map(n=>n.includes(".")?n:t.namespace+"."+n),t.audits);
  eq("Driver ordered full audit names "+i,[...H.maskLean(z.driver.raw).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),t.audits);
  ck("Retained raw proof restriction "+i,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(z.source.raw)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(z.driver.raw));available.add(t.module);
 }
 for(const row of R.rows){eq("Routing before "+row.name,H.textPin(row.full_before_utf8),row.before);eq("Routing after "+row.name,H.textPin(row.full_after_utf8),row.after);}
 eq("Whole workflow routing inverse",R.rows.find(r=>r.name==="workflow").full_after_utf8,D.workflow.raw);eq("Whole publisher routing inverse",R.rows.find(r=>r.name==="publisher").full_after_utf8,D.publisher.raw);
 const route=s=>s.replace(/Native46(?![0-9])/g,"Native47").replace(/native46(?![0-9])/g,"native47").replace(/NATIVE46(?![0-9])/g,"NATIVE47");
 eq("Exact native workflow successor",route(D.prior_workflow.raw).replace(JSON.stringify(D.prior_controller.pin),JSON.stringify(D.controller.pin)).replace("Copy225 exact existing objects","Copy229 exact existing objects"),D.workflow.raw);
 eq("Exact publisher namespace successor",route(D.prior_publisher.raw),D.publisher.raw);
 const minimum=4*Math.ceil(D.controller.pin.bytes/3)+2*Math.ceil(D.controller.pin.bytes/57)+4096;
 ck("Complete encoded bootstrap bound retained",R.native_bootstrap.prior_encoded_bound===3145728&&R.native_bootstrap.current_encoded_bound===3145728&&R.native_bootstrap.minimum_complete_encoded_envelope_bound===minimum&&minimum<=3145728);
 ck("Actual workflow syntax before execution",D.workflow.raw.includes('ast.parse(source_text')&&D.workflow.raw.includes('compile(parsed, "CONTROLLER.py", "exec", dont_inherit=True)')&&D.workflow.raw.includes("data=response.read(3145729)")&&D.workflow.raw.includes("assert len(data)<=3145728"));
 const g=after.activation_guard;ck("Exact current control peer guard",g.includes('"CLOSED_COMPACT_FINITE196_NATIVE47_CONTROL"')&&g.includes('peer["subject"]["controller"] == a["controller"]')&&g.includes('peer["subject"]["manifest"] == MANIFEST_PIN')&&g.includes('peer["subject"]["workflow"] == a["workflow"]')&&g.includes('peer["findings"] == []'));
 ck("Flat Root release guard",g.includes('release["controller"] == a["controller"]')&&g.includes('release["manifest"] == MANIFEST_PIN')&&g.includes('release["workflow"] == a["workflow"]')&&g.includes('release["peer"] == a["peer"]')&&g.includes('"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"'));
 ck("First run and sole activation file",g.includes('GITHUB_RUN_ATTEMPT"] == "1"')&&g.includes('GITHUB_RUN_NUMBER"] == "1"')&&g.includes('len(commit["files"]) == 1')&&g.includes('change["status"] == "added"'));
 ck("Publisher current peer precedes writes",D.publisher.raw.indexOf('peer.status!=="CLOSED_COMPACT_FINITE196_NATIVE47_CONTROL"')<D.publisher.raw.indexOf("const ap=await IO.put"));
 ck("Publisher exact expected-head nonforce update",D.publisher.raw.includes("expected_sha:head,sha:cm.structuredContent.sha,force:false"));
 ck("Publisher sole activation path",D.publisher.raw.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 ck("Retained current outcome partition and no retry",after.main.includes("usable_fresh_object")&&after.main.includes("EXPLICIT_UNINVOKED")&&after.main.includes('"automatic_retry_allowed": False'));
 eq("Source and type resource bounds",M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 ck("Separate complete Root-owned data gate",M.validation_data_preflight.required===true&&M.validation_data_preflight.before_native_activation===true&&M.validation_data_preflight.subject_compilation===false&&M.validation_data_preflight.provider_restore===false&&M.validation_data_preflight.Root_owned_execution_and_release===true);
 return {schema:"FRONTIER_NATIVE47_DISTINCT_CONTROL_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(c=>!c.ok),execution:{pure_static_metadata:1,controller:0,validator:0,compiler:0,source:0,type_driver:0,observer:0,adopter:0,publisher:0,original_endpoints:0,ref_mutations:0}};
}