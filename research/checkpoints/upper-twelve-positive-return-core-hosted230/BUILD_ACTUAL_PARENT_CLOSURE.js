function bindActual228Closure(draftFiles,actual,closed224,closed227,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),pretty=x=>JSON.stringify(x,null,2)+"\n";
 const adm=JSON.parse(actual.admission.raw),tr=JSON.parse(actual.transport.raw);
 const parent="OneEightLow111SmallSurvivorSuccessor",target="OneEightLow111UpperTwelvePositiveReturn";
 const fp=H.fingerprint;
 if(adm.module!==parent||adm.component_status!=="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"||
 adm.exact_source!=="1a17abdd414655d401c1c4517140ec49e3f2457f"||adm.exact_audit!=="a7a035a93585db5c063a657a3c6ad6c4631e70c1")throw Error("wrong actual parent admission");
 if(adm.native.run_id!==52529729731||adm.actual_gate_commands.length!==3||adm.actual_gate_commands.some(x=>x.returncode!==0))throw Error("actual parent gates");
 if(adm.root_independent_checks.length!==44||adm.root_independent_checks.some(x=>x.pass!==true))throw Error("Root actual admission report");
 const object=clone(adm.actual_generated_object);
 if(object.bytes!==3894032||object.sha256!=="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039"||object.git_blob_sha1!=="8d76c4f4321ac00e691d55cea1852d700a9c970e"||
 JSON.stringify(object)!==JSON.stringify(tr.original_object)||tr.module!==parent||tr.encoding!=="base64"||tr.parts.length!==10||tr.verified_roundtrip!==true)throw Error("original parent object/transport binding");
 const receiptPin={...actual.receipt.pin,raw_preserved:true};
 const admissionPin={...actual.admission.pin,status:adm.component_status,actual_receipt:receiptPin};
 const parts=tr.parts.map((x,i)=>{if(x.order!==i+1||!/^[0-9a-f]{40}$/.test(x.git_blob_sha1)||!/^[0-9a-f]{64}$/.test(x.sha256))throw Error("original part pins");return {...x,commit:actual.admission.pin.commit};});
 const identity={
 path:"objects/"+parent+".olean",resolved_path:null,exists:null,
 ...object,symlink:false,unchanged_during_read:null,
 expected:{bytes:object.bytes,sha256:object.sha256,git_blob_sha1:object.git_blob_sha1},
 binding_match:true,module:parent,baseline_path:null,status:"ROOT_ADMITTED_ORIGINAL_GENERATED_PROVIDER",
 identity_scope:"Original admitted native228r1t2 object. No fresh physical-presence, original48 membership or provider execution claim.",
 root_admission:clone(actual.admission.pin),actual_receipt:receiptPin
 };
 const oldIdentityRaw=draftFiles["reference/ready35/ACCEPTED_OBJECT_IDENTITIES_51.json"],ids=JSON.parse(oldIdentityRaw);
 if(ids.objects.length!==51||ids.objects.some(x=>x.module===parent))throw Error("historical51 preimage");
 const oldIdentityRows=JSON.stringify(ids.objects);
 ids.schema="p196-sole230-exact52-accepted-object-identities-v1";
 ids.original51_custody=fp(oldIdentityRaw);ids.original51_records_unchanged=true;
 ids.objects.push(identity);
 ids.qualification="All51 historical baseline rows remain exact; append only Root-admitted original repaired228 object. Existing35 selected providers are reused with no stage repetitions. No fresh physical presence is claimed.";
 const identityRaw=pretty(ids),identityPin=fp(identityRaw);
 if(JSON.stringify(ids.objects.slice(0,51))!==oldIdentityRows)throw Error("old51 changed");
 const oldGraph=JSON.parse(draftFiles["reference/ready35/SOURCE_IMPORT_CLOSURE.json"]);
 const imports={...clone(oldGraph.accepted_imports),[parent]:["OneEightLow111FifteenSixReduction"]};
 const graph={
 schema:"p196-sole230-minimal-accepted-import-closure-v1",source:fp(draftFiles["source/OneEightLow111UpperTwelvePositiveReturn.lean"]),
 direct_imports:[parent],topological_order:[...oldGraph.topological_order,parent],
 target_order:[target],target_imports:{[target]:[parent]},accepted_imports:imports,
 original_selected:clone(oldGraph.topological_order),selected_total:36,
 total_object_bytes:81937768,encoded_parts:72,
 all_selected_reachable:true,provider_compile_replay:0,original35_graph:fp(draftFiles["reference/ready35/SOURCE_IMPORT_CLOSURE.json"]),
 original35_manifest:fp(draftFiles["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),
 original51_identities:fp(oldIdentityRaw),new_admitted_provider228:{module:parent,admission:admissionPin,transport:actual.transport.pin,source:actual.source.pin,audit:actual.audit.pin,object,source_imports:["OneEightLow111FifteenSixReduction"]},
 source_peer_reused_without_rerun:{publication:"08bf1dfd9f788968e61e363b8341b2a816c0c4bf",main:fp(draftFiles["source_authority/INDEPENDENT_SOURCE_REVIEW.json"]),comparisons:148,assessments:18},
 qualification:"Only the exact admitted repaired228 provider is appended. Target230 source16/original18 and full literals remain unchanged; no original26 consumer, provider rebuild/replay or physical-presence assertion."
 };
 const graphRaw=pretty(graph),oldManifestRaw=draftFiles["reference/ready35/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],manifest=JSON.parse(oldManifestRaw),oldRows=JSON.stringify(manifest.objects);
 const row={module:parent,encoding:tr.encoding,parts,expected_object:{module:parent,...object},compressed_object:null,admission:admissionPin,
 provenance:{kind:"original_Root_admitted_native228r1t2_object",native_run_id:adm.native.run_id,original_member:"objects/"+parent+".olean",transport:actual.transport.pin,original48_member:false,source:actual.source.pin,full_audit:actual.audit.pin}};
 manifest.physical_custody_sha256=identityPin.sha256;manifest.target_order=[target];manifest.accepted_imports=imports;manifest.objects.push(row);
 manifest.provenance.graph=fp(graphRaw);manifest.provenance.exact_prior35=fp(oldManifestRaw);manifest.provenance.exact_prior51=fp(oldIdentityRaw);
 manifest.provenance.new_admitted228=admissionPin;manifest.provenance.original228_transport=actual.transport.pin;
 manifest.qualification="Exact prior35 carrier rows and51 identity rows retained; only Root-admitted repaired228 is appended.36 selected providers,52 historical identities,72 parts,81937768 raw bytes. No local restore or provider native stage occurred.";
 if(manifest.objects.length!==36||JSON.stringify(manifest.objects.slice(0,35))!==oldRows)throw Error("old35 changed");
 if(manifest.objects.reduce((n,x)=>n+x.expected_object.bytes,0)!==81937768||manifest.objects.reduce((n,x)=>n+x.parts.length,0)!==72)throw Error("actual closure totals");
 const newEvents=[
 {kind:"actual224_Root_admitted_unique_charge",scope:"224",admission:closed224.pin,actual_added_seconds:JSON.parse(closed224.raw).cost.actual_whole_wrapper_seconds,already_included_once:true,stage_repeats:0},
 {kind:"actual227_Root_admitted_unique_charge",scope:"227",admission:closed227.pin,actual_added_seconds:JSON.parse(closed227.raw).cost.actual_whole_wrapper_seconds,already_included_once:true,stage_repeats:0},
 {kind:"actual228r1t2_Root_admitted_unique_charge",scope:"228r1t2",admission:actual.admission.pin,receipt:receiptPin,actual_added_seconds:adm.cost.actual_whole_wrapper_seconds,
 actual_native_run:adm.native.run_id,already_included_once:true,leaf_seconds_included_not_added_again:true,
 original_charge_scope:adm.cost.original_charge_scope,optional_transport_not_zero_claimed:true,stage_repeats:0}
 ];
 function decimalUnits(s){const [a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));}
 const before="5617.1150358809926",sum=decimalUnits(before)+newEvents.reduce((n,x)=>n+decimalUnits(x.actual_added_seconds),0n);
 const known=(sum/10n**13n).toString()+"."+(sum%10n**13n).toString().padStart(13,"0");
 if(known!=="5779.5967993129926"||newEvents[2].actual_added_seconds!=="92.621486415")throw Error("actual cost join");
 const accounting={schema:"p196-sole230-current-actual-parent-and-accounting-v1",status:"OBSERVATION_ONLY_ROOT_FRESH_OPERATIVE_LEDGER_REQUIRED",
 known_lower_bound_seconds:known,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",
 fresh_activation_ledger:null,prior_original228_failure_observation:before,frozen_pending_draft_observation:"5686.9753128979926",
 new_actual_closed_events:newEvents,original_failed228_charge_already_counted_once:"63.810028137",failed_leaf_not_separately_added:"36.694869217",
 actual228_success_added_once:"92.621486415",parent228_admission:actual.admission.pin,
 pending_230_target_charge:null,all_future_actual_charges_require_Root_binding:true,original153_unchanged:true,
 bootstrap_transport_qualification:"Existing precontroller transport failures and retry eligibility history remain preserved. No zero wall/cost inference or retroactive native failure classification.",
 DATA_decode_correction:{publication:adm.root_data_transport_repair.publication,peer:adm.root_data_transport_repair.current_independent_peer,native_unchanged:true,not_a_new_native_event:true}};
 const history=JSON.parse(draftFiles["reference/PRESERVED_HISTORY.json"]);
 history.schema="p196-sole230-preserved-history-with-actual228-admission-v1";
 history.historical_latest_observation_pre230=clone(history.latest_observation);history.latest_observation=accounting;
 history.events.push(...newEvents);history.current230_scope="Only source230 is a new target. Parent228 object is actually admitted and all36 providers are reused without native repetition. Earlier scope fields remain historical.";
 history.actual228_success={admission:actual.admission.pin,transport:actual.transport.pin,receipt:receiptPin,object,original_source:actual.source.pin,full_audit:actual.audit.pin,all_prior_failures_retained:true};
 return {identityRaw,graphRaw,manifestRaw:pretty(manifest),accountingRaw:pretty(accounting),historyRaw:pretty(history),newProvider:row,identityRow:identity,newEvents};
}