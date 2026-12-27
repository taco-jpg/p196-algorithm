function constructCertifiedStageD(load,store,H) {
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{C,D,raw,json,put,check,need}=U;
 const inventory=load("CST:inventory"),rows=Object.fromEntries(inventory.modules.map(r=>[r.module,r]));
 const old=raw("donor/require_actual_dependencies.py"),ops=[];let value=old;
 const py=x=>x===null?"None":x===true?"True":x===false?"False":typeof x==="string"?JSON.stringify(x):typeof x==="number"?String(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":"{"+Object.entries(x).map(([k,v])=>py(k)+": "+py(v)).join(", ")+"}";
 function edit(from,to,n=1){const count=value.split(from).length-1;need(count===n&&count>0,"Stage D exact literal count");value=U.replace(value,from,to,count);ops.push({from,to,occurrences:count});}
 function descriptor(key,path,commit,planField,fields){
  const rec=json(key),module=rec.module,row=rows[module],pin=load("CST:pin:"+key);
  const required_fields=fields.map(k=>{need(Object.hasOwn(rec,k),"Actual FULL selector "+key+"."+k);return {field:[k],value:rec[k]};});
  return {path,module,commit,...pin,genuine_full:true,plan_sha_field:planField,module_identity:Object.fromEntries(["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"].map(k=>[k,row[k]])),direct_p196_imports:row.direct_p196_imports,required_fields};
 }
 const fulls=[
 descriptor("NativeFiniteTraceLabelAgreement_FULL","reference/native_finite_trace_label_full_acceptance.json","7428c845d29b218dd0e92d6d3a0eb1524c2106f7","native_finite_trace_label_full_acceptance_sha256",["schema","status","module","source_sha256","source_git_blob","source_bytes","object_sha256","object_git_blob","object_bytes","endpoints","full_kernel_acceptance","source_recompiles","old_import_compiles","old_proof_replays","original_intake_closed","P196"]),
 descriptor("Seed196Constructor_FULL","reference/native_seed_constructor_full_acceptance.json","cc512e03429ff8115ff923e3128152013d2e9ecf","native_seed_constructor_full_acceptance_sha256",["schema","status","FULL","full_kernel_acceptance","independent_full_accepted","module","source_git_blob","source_sha256","source_bytes","object_git_blob","object_sha256","object_bytes","endpoints","original_intake_closed","source_recompiles","old_proof_replays","P196"]),
 descriptor("facts_FULL","reference/native_sample_facts_full_acceptance.json",C.facts_FULL,"native_sample_facts_full_acceptance_sha256",["schema","status","acceptance_status","module","source_sha256","source_bytes","source","object","endpoints","full_kernel_acceptance","root_full_acceptance","new_target_compilations","official_replays","fresh_imported_axiom_audits","accepted_import_compiles","accepted_import_replays","original_and_decoder_permanently_closed","P196"])
 ];
 for(const [name,path,planField]of [["NativeSeededEdgeTrace","reference/native_seeded_edge_full_acceptance.json","native_seeded_edge_full_acceptance_sha256"],["NativeSeededLearnerTrace","reference/native_mixed_seeded_full_acceptance.json","native_mixed_seeded_full_acceptance_sha256"]]){
  const module="P196.FoldedDFAMonitor.NativeEncodingCompleteness."+name,row=rows[module];
  fulls.push({path,module,commit:null,bytes:null,sha256:null,git_blob:null,genuine_full:false,plan_sha_field:planField,module_identity:Object.fromEntries(["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"].map(k=>[k,row[k]??null])),direct_p196_imports:row.direct_p196_imports,required_fields:null,status:"PENDING_GENUINE_ROOT_FULL_NO_EXECUTION"});
 }
 const api=json("peer_API"),root=json("Root_API");
 const pick=(record,keys)=>keys.map(k=>{need(Object.hasOwn(record,k),"Actual current selector "+k);return {field:[k],value:record[k]};});
 const apiFields=pick(api,["schema","status","reviewed_commit","source_commit","module","source_bytes","source_sha256","source_git_blob","endpoints","endpoint_count","source_only","target_compiled","full_kernel_acceptance","execution_authorized","same_assignment","fully_qualified_Closed_retained","fully_qualified_Safe_retained","original_folded_seed_acceptance_retained","current_accepted_FULL_imports","current_pending_FULL_imports","prospective_imports","prospective_total_closure","P196"]);
 const rootFields=pick(root,["schema","status","source_commit","module","source","endpoint","endpoint_count","independent_peer","independent_review","source_only","compiler_calls","actual_object","full_kernel_acceptance","FactsSound_derived","initial_CNF_SAT_derived","fully_qualified_Closed_Safe_original_seed_retained","same_supplied_DFA_pool_label_assignment","prospective_imports","prospective_closure","current_genuine_FULL","current_pending_FULL_modules","execution_authorized","P196"]);
 const donor={};for(const [key,path]of [["plan","plan.json"],["inventory","compile_source/harness/import_inventory.json"],["requirements","requirements.json"],["checkout_index","checkout_payload_index.json"],["source_manifest","source_manifest.json"]])donor[key]={path:"reference/accepted_sample_facts_operations/"+path,...load("CST:pin:donor/"+path)};
 const constants={MODULE:C.module,SOURCE_PIN:load("CST:pin:source"),SOURCE_COMMIT:C.source_commit,SOURCE_API:{path:"compile_source/independent_source_API_review.json",...load("CST:pin:peer_API")},ROOT_API:{path:"reference/current_source_Root_API_review.json",...load("CST:pin:Root_API")},SOURCE_API_COMMIT:C.peer_API,ROOT_API_COMMIT:C.root_API,SOURCE_REQUEST_COMMIT:C.source_request_commit,DONOR_MODULE:"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate",DONOR_COMMIT:D.commit,DONOR:donor,FULLS:fulls,DIRECT:inventory.direct_p196_imports,EXTRA:fulls.map(x=>x.module),ENDPOINTS:C.endpoints,SOURCE_API_FIELDS:apiFields,ROOT_API_FIELDS:rootFields};
 let top=Object.entries(constants).map(([k,v])=>k+" = "+py(v)).join("\n")+"\n";
 top+="COUNTS = {'imports': 44, 'closure': 45, 'protected_paths': int('__CST_PROTECTED_COUNT__'), 'distinct_payloads': int('__CST_PAYLOAD_COUNT__'), 'new_destinations': int('__CST_NEW_DESTINATION_COUNT__'), 'checkout_payloads': int('__CST_CHECKOUT_COUNT__'), 'checkout_bytes': int('__CST_CHECKOUT_TOTAL_BYTES__'), 'checkout_maximum': int('__CST_CHECKOUT_MAXIMUM_BYTES__'), 'compile_protections': int('__CST_COMPILE_PROTECTION_COUNT__'), 'official_protections': int('__CST_OFFICIAL_PROTECTION_COUNT__')}\n\n";
 const start=old.indexOf('MODULE = '),end=old.indexOf('def need(');
 need(start>0&&end>start,"Exact donor constants span");edit(old.slice(start,end),top);
 edit('"""Bind the genuine SampleUnit FULL record and the independent Root source API for the current two sample-facts endpoints."""','"""Inert Certified dependency template; exact pending FULL records must precede review and execution."""');
 const fs=value.indexOf("def require_dependencies(package, plan):"),fe=value.indexOf("    inventory = read(package,",fs);need(fs>0&&fe>fs,"Exact donor current API guard span");
 const prefix=String.raw`def require_dependencies(package, plan):
    raise RuntimeError('INERT Certified preparation: genuine pending FULL records, final data pins and independent operations acceptance required')
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN['sha256'] and
         plan['source_bytes'] == SOURCE_PIN['bytes'] and plan['source_git_blob'] == SOURCE_PIN['git_blob'] and
         plan['accepted_dependencies'] == plan['required_dependencies'] == COUNTS['imports'] and
         plan['target_closure'] == COUNTS['closure'] and plan['pending_full_dependencies'] == 0 and
         plan['source_api_review_pending'] is False and plan['direct_full_acceptance_pending'] is False,
         'All 44 genuine accepted imports required before provider or runtime context')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DONOR_MODULE and donor_plan['accepted_dependencies'] == 39 and
         donor_plan['required_dependencies'] == 39 and donor_plan['target_closure'] == 40 and
         donor_plan['protected_paths'] == 126 and donor_plan['distinct_payloads'] == 122 and
         donor_plan['checkout_payload_count'] == 92 and plan['donor_operations']['commit'] == DONOR_COMMIT,
         'Exact accepted SampleFacts metadata; no historical validator invocation')
    need(len(FULLS) == len({d['module'] for d in FULLS}) == 5,
         'Five exact additions beyond the 39 accepted donor rows')
    for descriptor in FULLS:
        need(descriptor['genuine_full'] is True and
             type(descriptor['commit']) is str and re.fullmatch('[0-9a-f]{40}', descriptor['commit']) is not None and
             type(descriptor['sha256']) is str and re.fullmatch('[0-9a-f]{64}', descriptor['sha256']) is not None and
             type(descriptor['required_fields']) is list and descriptor['required_fields'],
             'No pending or reconstructed FULL descriptor may reach restoration')
        full = pinned(package, descriptor)
        need(full['module'] == descriptor['module'] and full['full_kernel_acceptance'] is True,
             'Exact genuine accepted FULL module')
        for expectation in descriptor['required_fields']:
            observed = field(full, expectation['field'])
            need(type(observed) is type(expectation['value']) and observed == expectation['value'],
                 'Actual immutable FULL selector without an invented schema field')
        need(plan[descriptor['plan_sha_field']] == descriptor['sha256'],
             'Every new FULL record is a current plan and dispatch input')
    api = pinned(package, SOURCE_API)
    root_api = pinned(package, ROOT_API)
    for record, expectations in [(api, SOURCE_API_FIELDS), (root_api, ROOT_API_FIELDS)]:
        for expectation in expectations:
            observed = field(record, expectation['field'])
            need(type(observed) is type(expectation['value']) and observed == expectation['value'],
                 'Exact independent source/API and Root-adoption selectors')
    need(api['reviewed_commit'] == SOURCE_REQUEST_COMMIT and api['source_commit'] == SOURCE_COMMIT and
         api['endpoints'] == ENDPOINTS == plan['endpoints'] and root_api['source_commit'] == SOURCE_COMMIT and
         root_api['independent_peer'] == SOURCE_API_COMMIT and
         plan['source_api_review_commit'] == SOURCE_API_COMMIT and
         plan['source_api_review_sha256'] == SOURCE_API['sha256'] and
         plan['source_Root_API_review_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_review']['commit'] == ROOT_API_COMMIT,
         'Distinct genuine source peer and Root adoption; historical 42+2 freeze counts stay historical')
`;
 edit(value.slice(fs,fe),prefix);
 const tailStart=value.indexOf("    inventory = read(package,",value.indexOf("def require_dependencies")),tailOld=value.slice(tailStart);let tail=tailOld;
 const changes=[["native-sample-facts-certificate","native-certified-seeded-learner-trace"],["PASS_EXACT_ACCEPTED_SAMPLE_UNIT_FULL_SAMPLE_FACTS_IMPORT_BINDING","PASS_EXACT_ACCEPTED_SEEDED_MIXED_SAMPLE_FACTS_CERTIFIED_IMPORT_BINDING"],["FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_44_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS"],["== 39","== 44"],["== 40","== 45"],["== 38","== 39"],["== 78","== 88"],["set(DIRECT)","set(EXTRA)"],["All 38 accepted donor rows retained exactly; only the actual SampleUnit pair is added","All 39 accepted donor rows retained exactly; only the five current imported additions are added"],["Exact current 39-import inventory","Exact current 44-import inventory"],["Exactly 78 accepted source/object paths","Exactly 88 accepted source/object paths"],["== 117","== 126"],["== 115","== 122"],["== 85","== 92"],["All 117 prior destinations and 115 payload locators unchanged","All 126 prior destinations and 122 payload locators unchanged"],["All 85 inherited checkout payloads","All 92 inherited checkout payloads"],["'accepted_dependency_modules':39,'complete_target_closure':40","'accepted_dependency_modules':44,'complete_target_closure':45"]];
 for(const [a,b]of changes){const n=tail.split(a).length-1;need(n>0,"Stage D suffix literal "+a);tail=U.replace(tail,a,b,n);}edit(tailOld,tail);
 let inverse=value;for(const op of [...ops].reverse())inverse=U.replace(inverse,op.to,op.from,op.occurrences);
 check("D guard exact source-block forward/inverse",inverse===old,{operations:ops.length},null);
 const guardPin=put("templates/require_actual_dependencies.py",value,true),derivations=load("CST:derivations");
 derivations.push({parent_commit:D.commit,parent_path:"require_actual_dependencies.py",parent:H.pinText(old),current_path:guardPin.path,current:guardPin,operations:ops,suffix_literal_operations:changes,exact_forward:true,exact_inverse:true,source_only:true,invocations:0});store("CST:derivations",derivations);
 const helpers=old.slice(old.indexOf("def need("),old.indexOf("def require_dependencies("));
 check("D six metadata helper bodies unchanged",value.includes(helpers),H.pinText(helpers),H.pinText(helpers));
 check("D three extra FULL records and two pending",fulls.filter(x=>x.genuine_full).length===3&&fulls.filter(x=>!x.genuine_full).length===2,fulls.map(x=>({module:x.module,genuine_full:x.genuine_full})),null);
 const binding=put("metadata/dependency_binding_template.json",{schema:"p196-certified-current-dependency-binding-template-v1",status:"INERT_THREE_EXTRA_FULL_BOUND_TWO_PENDING",target:constants.SOURCE_PIN,source_API:constants.SOURCE_API,Root_source_API:constants.ROOT_API,source_API_commit:C.peer_API,Root_source_API_commit:C.root_API,source_request_commit:C.source_request_commit,source_API_required_fields:apiFields,Root_source_API_required_fields:rootFields,accepted_donor:donor,donor_commit:D.commit,extra_FULLs:fulls,direct_imports:inventory.direct_p196_imports,source_freeze_counts:{accepted:42,pending:2,required:44,closure:45},final_operations_counts:null,execution_authorized:false});
 store("CST:dependencyBindings",fulls);store("CST:dependencyBindingPin",binding);
 put("metadata/current_program_derivations.json",{schema:"p196-certified-source-only-program-derivations-v1",source_only:true,subject_invocations:0,derivatives:derivations});
 return {guard:guardPin,binding,helpers_retained:6,records:load("CST:newChecks").length};
}
return constructCertifiedStageD;
