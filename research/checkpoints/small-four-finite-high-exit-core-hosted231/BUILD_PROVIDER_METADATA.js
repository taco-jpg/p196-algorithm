function buildSole231Metadata(B, C, H) {
 const clone=x=>JSON.parse(JSON.stringify(x)), encode=x=>JSON.stringify(x,null,2)+"\n";
 const need=(b,m)=>{if(!b)throw Error(m)};
 const p=C.parent;
 need(p.admission && p.receipt && p.transport && p.commit && p.root,"actual228 complete custody required");
 need(p.object.bytes===3894032 && p.object.sha256==="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039" && p.object.git_blob_sha1==="8d76c4f4321ac00e691d55cea1852d700a9c970e","exact original228 object");
 need(p.parts.length===10,"exact ten228 parts");
 const identity=clone(JSON.parse(B.identity));
 const beforeIdentities=clone(identity.objects);
 need(beforeIdentities.length===51,"baseline historical51");
 identity.schema="p196-historical52-accepted-object-identities-v1";
 identity.status="ROOT_ADMITTED_ORIGINAL_PROVIDER_BYTES_REMOTE_LOCATORS_BOUND";
 identity.complete=true;
 identity.original51_custody=H.fingerprint(B.identity);
 identity.original51_records_unchanged=true;
 identity.objects.push({
   path:"objects/OneEightLow111SmallSurvivorSuccessor.olean",resolved_path:null,exists:null,
   bytes:p.object.bytes,sha256:p.object.sha256,git_blob_sha1:p.object.git_blob_sha1,
   permissions:p.object.permissions,symlink:false,unchanged_during_read:null,
   expected:{bytes:p.object.bytes,sha256:p.object.sha256,git_blob_sha1:p.object.git_blob_sha1},
   binding_match:true,module:"OneEightLow111SmallSurvivorSuccessor",baseline_path:null,
   status:"ROOT_ADMITTED_ORIGINAL_GENERATED_PROVIDER",
   identity_scope:"Original admitted repaired228 native object, not a reconstructed object or a fresh colocated cache claim.",
   root_admission:p.admission,actual_receipt:{...p.receipt,raw_preserved:true}
 });
 identity.unresolved=[];
 identity.qualification="All prior51 historical rows are exact. Only original admitted228 is appended. This52-row identity collection is not the36-provider selection and is not a fresh physical-presence claim.";
 const identityText=encode(identity);
 const selected=clone(JSON.parse(B.graph).topological_order);
 selected.push("OneEightLow111SmallSurvivorSuccessor");
 const graph=clone(JSON.parse(B.graph));
 graph.schema="p196-sole231-source-import-closure-v1";
 graph.source=H.fingerprint(C.source);
 graph.direct_imports=["OneEightLow111SmallSurvivorSuccessor"];
 graph.topological_order=selected;
 graph.accepted_imports.OneEightLow111SmallSurvivorSuccessor=["OneEightLow111FifteenSixReduction"];
 graph.selected_total=36; graph.total_object_bytes=81937768; graph.encoded_parts=72;
 graph.baseline_graph=H.fingerprint(B.graph);
 graph.baseline35_graph_unchanged=true;
 graph.new_admitted_provider228={
   module:"OneEightLow111SmallSurvivorSuccessor",source:p.source,
   direct_imports:["OneEightLow111FifteenSixReduction"],
   object:p.object,admission:p.admission,receipt:p.receipt,transport:p.transport
 };
 graph.proof_only_successor={
   scope_id:"231",source:C.target.source_git_sha1,
   public_arities:[18,18,17],full_literal_arities:[18,18,17],
   source_peer_publication:"dd55cda85b12f96a9e74d5ef64c0acce36d0b64b",
   source_peer_blob:"57b33afec63b5733e598f218faf16e9f8199469d",
   source_changes:0,source_proof_suite_repeated:0
 };
 graph.qualification="The target imports only the accepted repaired228 module. Exact35 baseline providers plus original228 yield36; no229/230/232/233 or wrapper26 is selected. Earlier graph metadata is historical where explicitly retained.";
 graph.provider_compile_replay=0;
 const graphText=encode(graph);
 const closed=clone(JSON.parse(B.manifest));
 need(closed.objects.length===35,"baseline35 carrier rows");
 closed.physical_custody_sha256=H.fingerprint(identityText).sha256;
 closed.target_order=[C.target.module];
 closed.accepted_imports=clone(graph.accepted_imports);
 closed.objects.push({
   module:"OneEightLow111SmallSurvivorSuccessor",encoding:"base64",parts:p.parts,
   expected_object:{module:"OneEightLow111SmallSurvivorSuccessor",...p.object},
   compressed_object:null,
   admission:{...p.admission,status:"ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",actual_receipt:{...p.receipt,raw_preserved:true}},
   provenance:{kind:"original_Root_admitted_repaired228_object",native_run_id:52529729731,
     original_member:"objects/OneEightLow111SmallSurvivorSuccessor.olean",transport:p.transport,original48_member:false}
 });
 closed.complete=true;closed.unresolved=[];closed.activation_enabled=false;
 closed.provenance.previous_closed35=H.fingerprint(B.manifest);
 closed.provenance.graph=H.fingerprint(graphText);
 closed.provenance.actual228_admission=p.admission;
 closed.qualification="Original35 carrier rows remain exact. Ten ordered actual228 base64 parts are appended;36 providers/72 parts/81937768 decoded bytes. No provider compile, replay or physical cache claim. Complete means the immutable remote closure is bound, not activation approval.";
 need(identity.objects.length===52&&selected.length===36&&closed.objects.length===36,"counts52/36");
 need(closed.objects.reduce((n,x)=>n+x.parts.length,0)===72,"parts72");
 need(selected.reduce((n,name)=>n+identity.objects.find(x=>x.module===name).bytes,0)===81937768,"raw byte total");
 return {identity:identityText,graph:graphText,manifest:encode(closed),selected};
}
return {buildSole231Metadata};