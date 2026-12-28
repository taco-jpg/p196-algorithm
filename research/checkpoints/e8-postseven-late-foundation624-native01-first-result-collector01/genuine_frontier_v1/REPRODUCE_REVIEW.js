function reproducePostLateCollectorReview(inv,bodies){
 const H=eval(bodies[inv.helpers.H.git_blob]),G=eval(bodies[inv.helpers.G.git_blob]),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 for(const r of inv.inputs)if(typeof bodies[r.pin.git_blob]!=="string"||!eq(G.textPin(bodies[r.pin.git_blob]),r.pin))throw Error("input "+r.pin.git_blob);
 const read=p=>{const t=bodies[p.git_blob];if(typeof t!=="string"||!eq(G.textPin(t),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}))throw Error("reference "+p.git_blob);return t;},parse=p=>JSON.parse(read(p));
 const E=Object.fromEntries(Object.entries(inv.metadata).map(([k,pin])=>[k,{pin,text:read(pin)}])),h=parse(inv.metadata.handoff),P=parse(inv.metadata.packet),M=parse(inv.metadata.manifest);
 const obj=s=>{const r=M.payloads.find(r=>r.path.endsWith(s));if(!r)throw Error(s);return parse(r);};
 const X={handoff:h,packet:P,manifest:M,custody:parse(inv.metadata.custody),API:parse(P.API),derivation:parse(P.derivation),config:parse(P.config),contract:parse(P.contract),terminal:parse(P.producer.terminal),baseline_jobs:obj("/baseline/JOBS.json"),baseline_commit:obj("/baseline/COMMIT.json"),ownlog_guard:obj("/producer/OWNLOG_GUARD.json"),bodies};
 const funcs=Object.fromEntries(Object.entries(inv.verifiers).map(([k,p])=>[k,eval("("+read(p)+")")]));
 const R={controls:funcs.controls(X,H,G),canonical:funcs.canonical(parse(inv.canonical_evidence),h,P,obj("/baseline/PACKET.json"),H,G),final_bindings:funcs.final_bindings(E,H,G)};
 const sections={};for(const[k,r]of Object.entries(R)){if(!eq(r.checks,parse(inv.expected_checks[k]).checks))throw Error("independent reproduction "+k);sections[k]=r.checks.length;}
 const AX=parse(P.reproduction);
 if(AX.publisher!==read(P.publisher)||AX.workflow!==read(P.workflow_pin)||AX.baseline_publisher!==read(h.baseline.publisher)||AX.baseline_workflow!==read(h.baseline.workflow)||!eq(AX.config,X.config)||!eq(AX.derivation,X.derivation)||!eq(AX.terminal,X.terminal)||!eq(AX.baseline_jobs,X.baseline_jobs))throw Error("author reproduction source bindings");
 const a=eval("("+read(P.verifier)+")")(AX,G),api=a.api;delete a.api;
 if(!eq(G.textPin(JSON.stringify(a,null,2)+"\n"),P.checks)||!eq(api,X.API))throw Error("author checks/API exact");
 const gen=M.payloads.find(r=>r.path.endsWith("/generate_controls.js")),made=eval("("+read(gen)+")")(AX.baseline_publisher,AX.baseline_workflow,AX.config,G);
 if(made.publisher!==AX.publisher||made.workflow!==AX.workflow)throw Error("exact generator");
 return{schema:"p196.postlate-native01-collector-genuine-reproduction.v1",status:"PASS",subject:inv.subject,ordinary_inputs:inv.unique_inputs,ordinary_input_bytes:inv.unique_input_bytes,independent_check_count:Object.values(sections).reduce((s,n)=>s+n,0),sections,author_checks:a.check_count,author_checks_pin:G.textPin(JSON.stringify(a,null,2)+"\n"),author_checks_counted_as_independent:false,author_API_exact:true,author_generator_exact:true,network_calls:0,original_requests:0,opaque_body_reads:0,LOCAL_metadata_gets:0,runtime_actions:0,compiler_calls:0,ref_actions:0,actual_result_admission:null};
}
