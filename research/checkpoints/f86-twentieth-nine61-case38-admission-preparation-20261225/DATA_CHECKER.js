function verifyCase38ToNinePreparation(F,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||fp(s)[k]===p[k]);
 const code=F["prepared/run_gate.py"],old=F["historical07e47/run_gate.py"],d=J("CONTROLLER_PREPARATION_DELTA.json"),scope=J("prepared/PREPARATION_SCOPE.json"),status=J("prepared/PREPARATION_STATUS.json"),dep=J("prepared/DEPENDENCY_ADMISSION_RESOLUTION.json"),a=J("case38_admission/ROOT_NATIVE_ACCEPTANCE.json"),m=J("CURRENT_ACCEPTED60_IMPORTS.json"),claim=J("prepared/ACTUAL_NATIVE_CLAIM.json"),recovery=J("reference/ROOT_RECOVERY57.json"),interfaceData=J("CASE38_PUBLIC_INTERFACE_TRANSFER.json");
 const count=(s,x)=>s.split(x).length-1;
 let f=old,b=code;for(const[x,o]of d.operations.entries()){ck("controller forward unique "+x,count(f,o.before)===1);f=f.replace(o.before,o.after);}
 for(const[x,o]of [...d.operations].reverse().entries()){ck("controller inverse unique "+x,count(b,o.after)===1);b=b.replace(o.after,o.before);}
 ck("controller full forward",f===code);ck("controller full inverse",b===old);ck("controller complete pins",pin(old,d.baseline)&&pin(code,d.current));ck("exact3 controller changes",d.operations.length===3);
 const nb=J("historical07e47/NATIVE_UNIT_BOUNDARY.json"),span=s=>s.slice(s.indexOf(nb.start_marker),s.indexOf(nb.following_marker));
 ck("native unit whole3921 remains exact",span(code)===span(old)&&pin(span(code),nb)&&fp(span(code)).bytes===3921);
 ck("whole workflow unchanged",F["prepared/WORKFLOW.yml"]===F["historical07e47/WORKFLOW.yml"]&&pin(F["prepared/WORKFLOW.yml"],d.workflow_unchanged));
 ck("fence6 explicit",count(code,"NATIVE_FENCE = 6\n")===1&&claim.task.fence===6);
 ck("oldf1 snapshot preserved",J("historical07e47/ACTUAL_NATIVE_CLAIM.json").task.fence===1);
 ck("realRoot claim exact",eq(claim.task,recovery.active_claims["p196-r64-fourteen-three-nine-seven-twentieth-nine-native-61-1-1"])&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000);
 ck("Root recovery whole binding",pin(F["reference/ROOT_RECOVERY57.json"],claim.provenance.whole_body));
 ck("CaseRoot whole63038",fp(F["case38_admission/ROOT_NATIVE_ACCEPTANCE.json"]).bytes===63038&&fp(F["case38_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f");
 const atoms=[
 ["schema",a.schema===1],["status",a.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"],["native_acceptance",a.native_acceptance===true],["strict owner string",a.admission_owner==="Root64 / bowen"],["actual59to60 scope",eq(a.scope,{accepted_inputs_before:59,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:60,native_stages:3})],["supplier300 limits",eq(a.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864})],["source",a.source.sha256==="6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3"],["audit",a.audit.sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"],["object",a.new_object.sha256==="f84844a03b7d6be4e973f1aebb18c2bad9cea0676b5d26453bbf2b5e40efa988"]
 ];for(const[n,v]of atoms)ck("translated actual Case guard "+n,v);
 ck("Case strict owner predicate in prepared code",code.includes('case["admission_owner"] == "Root64 / bowen"')&&!code.includes('case["admission_owner"] == {"agent":64'));
 ck("accepted60 full exact manifest",fp(F["CURRENT_ACCEPTED60_IMPORTS.json"]).sha256==="37db1036ac54b326c0eb734526ad2396460379621c0666f2da95d027391a2b50"&&fp(F["CURRENT_ACCEPTED60_IMPORTS.json"]).bytes===946328);
 ck("actual60 and no placeholder61",m.imports.length===60&&eq(m.records,[])&&m.imports.at(-1).module===a.source.module&&m.imports.at(-1).object.sha256===a.new_object.sha256);
 const ma=J("CURRENT60_MANIFEST_AUTHORITY_BINDING.json");ck("accepted60 prior genuine approval binds hash",ma.genuine_control.commit==="003078c7da50dbd231f52eec378a1b803819395b"&&ma.genuine_control.approved_manifest_sha256===fp(F["CURRENT_ACCEPTED60_IMPORTS.json"]).sha256);
 ck("component whole owner-fixed provider",pin(F["reference/CURRENT_STRICT_CASE60_PROVIDER.py.txt"],ma.current_strict_Case_component)&&F["reference/CURRENT_STRICT_CASE60_PROVIDER.py.txt"].includes('acceptance["admission_owner"] == "Root64 / bowen"'));
 ck("component genuine correction review preserved",J("reference/CASE_OWNER_REPAIR_REVIEW.json").status==="PASS_STRICT_ADMISSION_OWNER_SELECTOR_REPAIR_UNEXECUTED");
 const historical=J("historical0e919/scalar60/CURRENT_DECLARATION_INTERFACE.json");
 ck("old and admitted complete source types byteequal",a.complete_source_type===historical.complete_source_type&&interfaceData.complete_source_type===a.complete_source_type);
 ck("old and admitted complete audit types byteequal",a.complete_literal_audit_type===historical.complete_literal_audit_type&&interfaceData.complete_literal_audit_type===a.complete_literal_audit_type);
 ck("full original17 14 five preserved",interfaceData.original_binders===17&&interfaceData.original_premises===14&&interfaceData.original_conclusion_implications===5&&interfaceData.additional_public_premises===0);
 const sourceAuth=Object.values(J("historical07e47/SOURCE_CURRENT_BINDINGS.json").source_authorities)[0];
 ck("target source whole unchanged",pin(F[sourceAuth.source_file],sourceAuth.review_source));
 ck("target audit whole unchanged",pin(F[sourceAuth.audit_file],sourceAuth.review_audit));
 ck("genuine source review whole unchanged",fp(F[sourceAuth.file]).sha256===sourceAuth.sha256&&fp(F[sourceAuth.file]).bytes===sourceAuth.bytes);
 ck("companion candidate exact",eq(J(sourceAuth.bindings_file).candidate,sourceAuth.bindings_candidate));
 ck("genuine Root source auth whole unchanged",fp(F["twentieth_nine_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]).sha256==="1f0c1a51b9f39ee0f3c5417722828ac10772c1a1188ff599993a79c689dee67c");
 ck("source-authority validator unchanged",code.slice(code.indexOf("def validate_current_source_boundary("))===old.slice(old.indexOf("def validate_current_source_boundary(")));
 ck("prospective61 gate stays blocked",code.includes("CURRENT_PROVIDER_INTERFACE_COMPLETE = False")&&code.includes("ADMISSION_COMMIT = None")&&code.includes('raise RuntimeError("TwentiethNine61 provider interface is not sealed: accepted61 is not inferred")'));
 ck("no weakening of final61 source join",code.includes('resolution["current_accepted_input_count"] == 61'));
 ck("current actualpool60",scope.actual_accepted_inputs===60&&status.current_accepted_pool===60&&dep.current_accepted_input_count===60);
 ck("only Twentieth native supplier pending",eq(scope.missing_supplier_admissions,["SevenTwentieth"])&&dep.Case_admission==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&dep.Twentieth_admission===null&&dep.accepted61_manifest===null&&dep.supplier_native_accepted_now===false);
 ck("status still disabled",status.enabled===false&&Object.values(status.unresolved).every(x=>x===null)&&scope.native_provider_interface_complete===false);
 ck("consumer1200 unchanged",status.consumer_limits.cpu_seconds===1200&&status.consumer_limits.wall_seconds===1200&&status.supplier_limits.Case38.cpu_seconds===300&&status.supplier_limits.Case38.wall_seconds===300);
 const cl=J("prepared/EXACT_SOURCE_CLOSURE.json"),oldcl=J("historical07e47/EXACT_SOURCE_CLOSURE.json"),graph=cl.graph;
 ck("whole target dependency graph unchanged",eq(graph,oldcl.graph)&&eq(cl.target_graph,oldcl.target_graph)&&eq(cl.proposed_accepted61_graph,oldcl.proposed_accepted61_graph));
 ck("accepted60 graph from actual manifests",eq(cl.current_accepted60_graph,Object.fromEntries(m.imports.map(x=>[x.module,x.imports])))&&Object.keys(cl.current_accepted60_graph).length===60);
 ck("one pending supplier physicalgraph",cl.pending_suppliers.length===1&&cl.pending_suppliers[0]==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport");
 const names=new Set(Object.keys(graph));let pe=0,se=0;for(const ns of Object.values(graph))for(const n of ns){if(names.has(n))pe++;else if(n==="Std")se++;else ck("unexpected graph dependency "+n,false);}
 ck("prospective62 99 5 exact",names.size===62&&pe===99&&se===5&&cl.total_nodes===62&&cl.project_edges===99&&cl.standard_edges===5);
 const reached=new Set();function visit(n){if(reached.has(n)||!graph[n])return;reached.add(n);for(const k of graph[n])visit(k);}visit(scope.target);ck("all62 reachable from actual target",reached.size===62);
 for(const spec of J("METADATA_TRANSFER_DELTA.json").operations){let aa=J(spec.before_file),bb=J(spec.file);for(const g of spec.groups){ck(spec.file+" before "+g.path[0],Object.hasOwn(aa,g.path[0])===g.before_present&&(!g.before_present||eq(aa[g.path[0]],g.before)));if(g.after_present)aa[g.path[0]]=g.after;else delete aa[g.path[0]];}for(const g of [...spec.groups].reverse()){ck(spec.file+" after "+g.path[0],Object.hasOwn(bb,g.path[0])===g.after_present&&(!g.after_present||eq(bb[g.path[0]],g.after)));if(g.before_present)bb[g.path[0]]=g.before;else delete bb[g.path[0]];}ck(spec.file+" forward exact values",eq(aa,J(spec.file)));ck(spec.file+" inverse exact values",eq(bb,J(spec.before_file)));ck(spec.file+" exact whole beforeafter pins",pin(F[spec.before_file],spec.before)&&pin(F[spec.file],spec.after));}
 ck("no accepted61 or operational gate pins written",!Object.hasOwn(F,"accepted_imports.json")&&!Object.hasOwn(F,"gate_pins.json")&&!Object.hasOwn(F,"prepared/gate_pins.json")&&J("prepared/FUTURE_GATE_PIN_CHANGES.json").accepted61_manifest===null);
 ck("no target proof construction",status.new_proofs_authored===0&&status.historical_suites_reexecuted===false&&Object.values(status.execution).every(x=>x===0));
 const failed=C.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_CASE38_TO_NINE_PREPARATION_DATA":"PASS_CASE38_TO_NINE_PREPARATION_DATA_BLOCKED_ON_TWENTIETH",check_count:C.length,failed_count:failed.length,failed,checks:C,historical_suites_reexecuted:false,controller_helper_verifier_decoder_Lean_native_original_execution:0};
}
