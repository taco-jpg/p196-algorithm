function build227ProviderData(baseline,target,transport,admission,admissionRef,receiptRef,transportRef,fingerprint) {
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const oldIdentity=JSON.parse(baseline["ACCEPTED_OBJECT_IDENTITIES_50.json"]),oldClosed=JSON.parse(baseline["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 const module="OneEightLow111FifteenSixReduction",object=transport.original_object;
 if(oldIdentity.objects.length!==50||oldClosed.objects.length!==34)throw Error("Baseline provider counts differ");
 if(JSON.stringify(object)!==JSON.stringify(admission.actual_generated_object)||admission.module!==module||admission.original_receipt_status!=="PASS_FIFTEEN_SIX_REDUCTION_CORE")throw Error("Actual221 object authority differs");
 if(transport.parts.length!==9||transport.encoding!=="base64"||transport.original_native_run_id!==52504854872)throw Error("Actual221 exact transport differs");
 const expected={bytes:object.bytes,sha256:object.sha256,git_blob_sha1:object.git_blob_sha1};
 const newRow={
  path:"objects/"+module+".olean",resolved_path:null,exists:null,...expected,permissions:object.permissions,symlink:false,
  unchanged_during_read:null,expected:clone(expected),binding_match:true,module,baseline_path:null,
  status:"ROOT_ADMITTED_GENERATED_PROVIDER_REMOTE_CONTENT_VERIFIED",
  identity_scope:"Actual native221 original generated object is bound through its complete original public receipt, Root admission and exact nine-part transport manifest. This is not an original48 physical snapshot or a current executor-presence claim. No new decode or provider verification is claimed here.",
  root_admission:clone(admissionRef),actual_receipt:clone(receiptRef),object_transport:clone(transportRef)
 };
 const identity={
  schema:"p196-original50-plus-admitted221-object-identities-v1",status:"HISTORICAL_ROOT_ADMITTED_IDENTITIES_WITH_EXACT_REMOTE_CARRIERS",complete:true,
  original50_custody:fingerprint(baseline["ACCEPTED_OBJECT_IDENTITIES_50.json"]),original50_records_unchanged:true,
  original49_custody:clone(oldIdentity.original49_custody),original49_records_unchanged:true,
  original48_custody:clone(oldIdentity.original48_custody),original48_records_unchanged:true,
  objects:[...clone(oldIdentity.objects),newRow],unresolved:[],
  qualification:"All50 historical identity rows remain exact; the51st is actual admitted221. Only35 source-reachable providers are selected. No current host presence, provider execution or additional native acceptance is inferred."
 };
 const identityText=json(identity);
 const objects=[...clone(oldClosed.objects),{
  module,encoding:"base64",
  parts:transport.parts.map(x=>({...clone(x),commit:admissionRef.commit})),
  expected_object:{module,...clone(object)},compressed_object:null,
  admission:{scope:"REUSE_ROOT_ADMITTED_NATIVE221_GENERATED_OBJECT; no repeated provider compile or replay",...clone(admissionRef),actual_receipt:clone(receiptRef)},
  provenance:{kind:"root_admitted_native221_original_generated_object",native_run_id:52504854872,native_artifact_id:18138700749,original_member:"objects/"+module+".olean",transport:clone(transportRef),ordered_raw_base64_parts:9,root_verified_decoded_bytes:true,current_preparation_decode_or_materialization:false,original48_member:false}
 }];
 const acceptedImports={...clone(oldClosed.accepted_imports),[module]:["OneEightLow111ZeroNineFiniteRun"]};
 const topological=objects.map(x=>x.module),selectedSet=new Set(topological);
 if(target.source_imports.length!==1||target.source_imports[0]!==module)throw Error("Current core import is not sole actual221");
 const active=new Set(),visited=new Set();
 function visit(name){if(name==="Std")return;if(active.has(name))throw Error("Import cycle");if(visited.has(name))return;active.add(name);if(!acceptedImports[name])throw Error("Missing accepted dependency "+name);for(const dep of acceptedImports[name])visit(dep);active.delete(name);visited.add(name);}
 for(const dep of target.source_imports)visit(dep);
 if(visited.size!==35||[...visited].some(x=>!selectedSet.has(x)))throw Error("Exact source closure is not35");
 const graph={
  schema:"p196-positive-maxima227-minimal-provider-closure-v1",source:{bytes:target.source_pin[0],sha256:target.source_pin[1],git_blob_sha1:target.source_git_sha1,mode:"100644"},
  target_order:[target.module],direct_imports:clone(target.source_imports),topological_order:topological,
  accepted_imports:acceptedImports,selected_total:35,historical_identity_count:51,
  original_selected:33,retained_admitted208:1,new_admitted221:1,
  total_object_bytes:objects.reduce((n,r)=>n+r.expected_object.bytes,0),encoded_parts:objects.reduce((n,r)=>n+r.parts.length,0),
  inherited_closed221_manifest:fingerprint(baseline["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),
  historical_identities:fingerprint(identityText),
  source221:{bytes:29175,sha256:"9fb40e696dffbdc1e63b3f10260f18b95e1634386c4bde964fc5d7613305d468",git_blob_sha1:"bff3256ab85d94c2da1c5a9f1a82353955686a93",mode:"100644"},
  source221_direct_imports:["OneEightLow111ZeroNineFiniteRun"],actual221_admission:clone(admissionRef),
  all_selected_reachable:true,current_physical_presence_claimed:false,provider_compile_replay:0,
  excluded_historical_modules:identity.objects.filter(x=>!selectedSet.has(x.module)).map(x=>x.module),
  qualification:"The core imports accepted221 only. Its exact import is accepted208, whose retained33-provider cone is unchanged. Generic226, its full26 wrapper,197,207 and all other unselected identities are not imported."
 };
 if(graph.total_object_bytes!==78043736||graph.encoded_parts!==62)throw Error("Source-derived size/part totals differ");
 const graphText=json(graph);
 const closed={
  schema:"p196-closed-accepted-object-carriers-v1",complete:true,physical_custody_sha256:fingerprint(identityText).sha256,
  target_order:[target.module],accepted_imports:acceptedImports,objects,unresolved:[],activation_enabled:false,
  provenance:{actual221_control:"aff34d425c7f9aa55336aadef52f28853402a30c",inherited_closed221_manifest:fingerprint(baseline["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),original_closed48:clone(oldClosed.provenance.original_closed48),original_physical48:clone(oldClosed.provenance.original_physical48),unchanged_historical50:fingerprint(baseline["ACCEPTED_OBJECT_IDENTITIES_50.json"]),historical51:fingerprint(identityText),graph:fingerprint(graphText),separately_admitted221:clone(admissionRef)},
  qualification:"All34 inherited carrier rows remain exact. Add only actual221 original generated object with nine original base64 parts.35 selected providers,62 parts,78043736 decoded bytes. No provider compile/replay and no new physical cache claim."
 };
 return {identity:identityText,graph:graphText,closed:json(closed),counts:{historical:51,selected:35,carriers:35,restored:35,finalized:35,authority:35},objects,selected:topological};
}