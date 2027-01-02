function reviewNative35AuthorityComponent(d,I,F,H) {
 const checks=[];
 const eq=(name,actual,expected)=>checks.push({name,pass:H.equal(actual,expected)});
 const ok=(name,condition)=>checks.push({name,pass:condition===true});
 const pin=(name,w)=>{ok(name+" complete wrapper",!!w&&typeof w.raw==="string"&&!!w.pin);eq(name+" whole identity",H.textPin(w.raw),w.pin);};
 const entries=Object.entries(I.input_map.data.documents);
 eq("Exactly forty immutable input wrappers",entries.length,40);
 eq("Exactly thirty-nine distinct immutable input blobs",new Set(entries.map(x=>x[1].pin.git_blob)).size,39);
 for(const [name,row] of entries){
  const w=d[name];pin("Input "+name,w);eq("Input map pin "+name,w.pin,row.pin);
  if(row.format==="json"){ok("Parsed JSON exists "+name,!!w.data);eq("Whole parsed JSON "+name,JSON.parse(w.raw),w.data);}
  else eq("Exact supported raw format "+name,row.format,"utf8");
 }
 for(const [name,w] of Object.entries(I.support))pin("Support "+name,w);
 pin("Component",I.component);pin("Input map",I.input_map);
 pin("Final caller controller",I.final.controller);pin("Final caller manifest",I.final.manifest);pin("Final caller assertion",I.final.assertion);
 const P=d.actual195.data,P0=d.actual192.data,A=d.native34_adoption.data,R=d.native34_ratification.data,C=d.current1130.data,C0=d.current1125.data;
 eq("Fresh provider schema",P.schema,"P196_ACTUAL195_QUALIFIED_PROVIDER_TABLE_V1");
 eq("Fresh provider status",P.status,"ACTUAL_COMPLETE_FINITE196_NATIVE34_PARTITION_ADOPTED");
 eq("Fresh count",P.providers.length,195);
 eq("Unique current module names",new Set(P.providers.map(x=>x.module)).size,195);
 eq("All first192 provider records literal",P.providers.slice(0,192),P0.providers);
 eq("Only the three exact admitted records appended",P.providers.slice(192),A.source_and_type_admissions);
 eq("Complete provider count accounting",P.counts,{prior_qualified:192,new_source_and_type_admissions:3,providers:195,total_object_bytes:105690600,new_object_bytes:2124296,new_public_types:7,new_ordered_audits:7});
 eq("Whole copied-object byte sum",P.providers.reduce((n,r)=>n+r.object.bytes,0),105690600);
 eq("New-object byte sum",P.providers.slice(192).reduce((n,r)=>n+r.object.bytes,0),2124296);
 const admissionKeys=["index","module","source","object","status","original_run","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","driver","evidence","object_member","type_object_member","scope","source_peer","source_API","imports"].sort();
 const expectedSources=["27b7ad77b00fa49c6b3b44d74e212230205d1e51","ba4d892764a25c0f45e9c0b1e5a474a891bc2906","507f5a179143870b850e60f6ed736411a47694e4"];
 for(let i=0;i<3;i++){
  const row=A.source_and_type_admissions[i];
  eq("All admission selectors present "+i,Object.keys(row).sort(),admissionKeys);
  eq("Exact admitted source "+i,row.source.git_blob,expectedSources[i]);
  eq("Exact admitted index "+i,row.index,i);
  eq("Full public type count "+i,row.public_types,[3,2,2][i]);
  eq("Ordered source and type audits agree "+i,row.ordered_source_audits,row.ordered_type_audits);
  eq("Full audit count "+i,row.ordered_source_audits.length,[3,2,2][i]);
 }
 eq("Fresh complete current count",C.count,1130);eq("Exact prior current count",C.prior_count,1125);
 eq("Exactly five entered sources",C.entered_native34_count,5);
 eq("Five exact disposition records retained",C.entered_native34,A.consumed);
 eq("Current ledger is prior1125 plus consumed five",C.excluded_source_ids,[...new Set([...C0.excluded_source_ids,...A.consumed.map(x=>x.source.git_blob)])].sort());
 eq("Current ledger length and uniqueness",new Set(C.excluded_source_ids).size,1130);
 eq("Exactly two rejected sources",A.rejected_sources.map(x=>x.source.git_blob),["95f931e38b8907dd483605fd1ab61492a3323811","763f5d618b19a896d14ce171aba05cf6829102e8"]);
 for(const row of A.rejected_sources){
  ok("Rejected source consumed "+row.index,C.excluded_source_ids.includes(row.source.git_blob));
  ok("Rejected source absent from provider table "+row.index,!P.providers.some(x=>x.source.git_blob===row.source.git_blob));
 }
 for(const k of ["uninvoked","unresolved_sources","no_source_entry"])eq("Native34 no "+k,A[k],[]);
 eq("Exact outer binary keys",Object.keys(P.binary_full_readback),["prior192","native34"]);
 eq("Full prior192 binary subtree literal",P.binary_full_readback.prior192,P0.binary_full_readback);
 eq("Native34 binary receipt literal",P.binary_full_readback.native34,A.binary_full_readback);
 eq("Historical prior192 inner keys unchanged",Object.keys(P0.binary_full_readback),["prior189","native32"]);
 eq("Ratification exact fresh key set",Object.keys(R).sort(),["schema","status","prior_authority","actual_authority","postcheck","adopter","observer","origin","actual_evidence","counts","admitted","rejected","historical_native33_zero_entry","execution","closed_routes","original196","unrestricted_all_N_DFA","qualification"].sort());
 eq("Ratification exact prior authority",R.prior_authority,{providers:d.actual192.pin,current:d.current1125.pin,adoption:d.native32_adoption.pin,ratification:d.native32_ratification.pin});
 eq("Ratification exact fresh authority",R.actual_authority,{providers:d.actual195.pin,current:d.current1130.pin,adoption:d.native34_adoption.pin});
 eq("Fresh original execution ledger",R.execution,{publisher:1,native:1,source:5,imported_type:3,original_job_log:1,observer_invocations:1,observer_completions:1,valid_observations:1,data_adopter:1});
 eq("Historical Native32 all six fields",A.prior_native32_observer_execution,{actual_observer_invocations:2,complete_results:2,valid_results:1,source_specific_invocations:1,source_specific_complete_results:1,original_job_log_requests:1});
 eq("Native33 creates no adoption",d.zero33.data.new_adoption_created,false);
 eq("Native33 actual source entries",d.zero33.data.execution.source_compiler_invocations,0);
 eq("Native33 actual type entries",d.zero33.data.execution.imported_type_invocations,0);
 eq("Native33 actual observer entries",d.zero33.data.execution.actual_observer_invocations,0);
 eq("Native33 actual adopter entries",d.zero33.data.execution.actual_adopter_invocations,0);
 eq("Original196 remains open",R.original196,"OPEN");
 eq("Unrestricted all-N DFA remains open",R.unrestricted_all_N_DFA,"OPEN");
 ok("Closed routes is the exact fresh textual field",typeof R.closed_routes==="string"&&R.closed_routes.includes("All34"));
 eq("Exact original run",A.origin.run_id,53246998944);
 eq("Exact original job",A.origin.job_id,164895268444);
 eq("Exact original head",A.origin.head,"f472c69bb9c5b7dcae47317c86b0e300b89ef399");
 const v=F.validateNative34Authority(d,H),block=F.buildNative35AuthorityBlock(d,H),s=F.checkNative35ProviderAuthorityBranch(d,H);
 eq("Validator full result byte-identical",JSON.stringify(v,null,2)+"\n",I.support.validation_result.raw);
 eq("Validator297 zero findings",[v.comparisons,v.findings.length],[297,0]);
 eq("Builder full emitted block byte-identical",block,I.support.block.raw);
 eq("Semantic assertion full result byte-identical",JSON.stringify(s,null,2)+"\n",I.support.semantic_result.raw);
 eq("Semantic assertion30 zero findings",[s.comparisons,s.findings.length],[30,0]);
 eq("Actual twelve-clause predicate passes",s.actual.value,true);
 eq("Wrong outer prior189 key fails only custody",[s.negative_control.value,s.negative_control.false_conjuncts],[false,[11]]);
 const mf=I.final.manifest.data,controller=I.final.controller.raw;
 for(const k of ["actual192","actual195","current1130","native34_adoption","native34_ratification"])eq("Final caller baseline "+k,mf.baseline[k],d[k].pin);
 eq("Final caller exact original manifest",mf.baseline.native34_original_manifest,d.prior_manifest.pin);
 eq("Final caller copied providers",mf.counts.copied_providers,195);
 eq("Final caller copied object bytes",mf.counts.copied_object_bytes,105690600);
 const binding='prior_manifest34 = json.loads(get_blob(m["baseline"]["native34_original_manifest"]))';
 eq("Exact original-manifest caller binding once",controller.split(binding).length-1,1);
 eq("Exact reviewed authority block appears once",controller.split(block).length-1,1);
 ok("Original-manifest caller binding precedes block",controller.indexOf(binding)>=0&&controller.indexOf(binding)<controller.indexOf(block));
 ok("Inherited numeric runtime literal retained",controller.includes("native311-runtime-")&&d.prior_controller.raw.includes("native311-runtime-"));
 const sf=F.checkNative35ProviderAuthorityBranch({...d,manifest:I.final.manifest},H);
 eq("Manifest-bound semantic result byte-identical",JSON.stringify(sf,null,2)+"\n",I.final.assertion.raw);
 eq("Manifest-bound semantic30 zero findings",[sf.comparisons,sf.findings.length],[30,0]);
 const findings=checks.filter(x=>!x.pass);
 return {schema:"P196_NATIVE35_AUTHORITY_DISTINCT_STATIC_REVIEW_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_DISTINCT_COMPONENT_REVIEW",comparisons:checks.length,findings,checks,reproduced:{validator:{comparisons:v.comparisons,findings:v.findings.length,pin:H.textPin(JSON.stringify(v,null,2)+"\n")},block:H.textPin(block),component_assertion:{comparisons:s.comparisons,findings:s.findings.length,pin:H.textPin(JSON.stringify(s,null,2)+"\n")},manifest_assertion:{comparisons:sf.comparisons,findings:sf.findings.length,pin:H.textPin(JSON.stringify(sf,null,2)+"\n")}},execution:{pure_javascript:true,python:0,native:0,source:0,imported_type:0,provider:0,observer:0,adopter:0,original_endpoints:0,publisher:0,refs:0},scope:"Exact authority-component review only. Fresh mathematical source selection, full final control review and actual activation remain separately owned by Root."};
}
