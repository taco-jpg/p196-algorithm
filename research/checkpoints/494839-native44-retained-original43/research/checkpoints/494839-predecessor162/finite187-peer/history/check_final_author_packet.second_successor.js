function compareAuthorPacket(ctx,H,extract){
 const checks=[],called=[];
 const eq=(name,a,b=true)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({name,pass,actual:a,expected:b});if(!pass)throw Error(name);};
 const P=ctx.packet_index.value,M=ctx.manifest.value,A=ctx.called.value;
 eq("255 indexed paths",P.files.length,255);
 eq("unique indexed paths",new Set(P.files.map(x=>x.path)).size,255);
 const paths=new Map(P.files.map(x=>[x.path,x]));
 for(const row of P.files){
  if(row.full_readback===true)eq("direct full readback "+row.path,row.full_readback,true);
  else{
   eq("known part-preserved logical whole "+row.path,["extraction/RESULT_DATA.json","generated/DECLARATIONS.json","generated/PARTITIONS.json"].includes(row.path),true);
   eq("whole created "+row.path,row.whole_blob_created,true);
   eq("all whole bytes retained via parts "+row.path,row.all_bytes_full_readback_via_parts,true);
   eq("transport descriptor independently read back "+row.path,paths.get(row.transport).full_readback,true);
  }
 }
 eq("manifest index binding",ctx.handoff.value.index,ctx.packet_index.pin);
 eq("manifest binding",ctx.handoff.value.manifest,ctx.manifest.pin);
 eq("source index binding",M.source_index,ctx.source_index.pin);
 eq("finite API binding",M.public_api,ctx.finite_api.pin);
 eq("called API binding",M.called_api,ctx.called.pin);
 eq("publication binding",M.source_publication,ctx.publication.pin);
 for(const row of ctx.source_index.value.files){
  const p=paths.get("generated/"+row.path);
  eq("subject path "+row.module,!!p,true);
  eq("subject body "+row.module,p.pin,row.pin);
  eq("subject status "+row.module,p.prior_status,"NOT_INVOKED");
 }
 for(const row of ctx.extraction_index.value.files)
  eq("coherent original extraction "+row.path,paths.get("extraction/"+row.path).pin,row.pin);
 eq("complete original extraction index",paths.get("extraction/EXTRACTION_INDEX.json").pin,ctx.extraction_index.pin);
 const prior=new Map(ctx.old_api.value.records.map(x=>[x.module+"."+x.declaration.name,x]));
 const sources=new Map(ctx.sources.map(x=>[x.module,x]));
 const oldSources=new Map(ctx.old_index.value.files.map(x=>[x.module,x]));
 const oldHelpers=new Map(ctx.helper_api.value.records.map(x=>[x.module+"."+x.name,x]));
 eq("189 retained prior APIs",A.prior_forest_records.length,189);
 for(const row of A.prior_forest_records){
  const k=row.module+"."+row.declaration.name,d=row.declaration;
  eq("exact prior full API "+k,row,prior.get(k));
  eq("exact prior source pin "+k,row.source,oldSources.get(row.module).pin);
  for(const field of ["full","type","body"])eq("prior "+field+" pin "+k,H.pin(d[field]),d[field+"_pin"]);
  called.push({role:"REUSED_PRIOR_PEER_CLOSED_API",record:row,exact_prior_record_pin:H.pin(JSON.stringify(prior.get(k))),source_proof_replayed:false});
 }
 eq("16 generic called APIs",A.generic_records.length,16);
 for(const row of A.generic_records){
  const k=row.module+"."+row.name,s=sources.get(row.module),d=extract(s.text,row.name);
  eq("generic prior API exact "+k,row,oldHelpers.get(k));
  eq("generic source exact "+k,H.pin(s.text),row.source);
  eq("generic retained lossless delimiter "+k,row.type+row.separator+row.body,row.full);
  for(const field of ["full","type","body"]){
   const expected=field==="body" ? (row.independent_extracted_body ?? row.body) : row[field];
   eq("generic interval "+field+" "+k,d[field],expected);
   eq("generic pin "+field+" "+k,H.pin(row[field]),row[field+"_pin"]);
  }
  called.push({role:"EXACT_FULL_SOURCE_API",record:row,independent_extraction:d});
 }
 eq("two exact Forest extensions",A.forest_extension_records.length,2);
 for(const row of A.forest_extension_records){
  const k=row.module+"."+row.name,s=sources.get(row.module),d=extract(s.text,row.name);
  eq("extension source "+k,H.pin(s.text),row.source);
  for(const field of ["full","type","body"]){
   eq("extension complete "+field+" "+k,d[field],row[field]);
   eq("extension pin "+field+" "+k,H.pin(row[field]),row[field+"_pin"]);
  }
  called.push({role:"EXACT_FULL_SOURCE_API",record:row,independent_extraction:d});
 }
 eq("207 complete called records",called.length,207);
 eq("no author Lean invocation",A.Lean_invocations,0);
 return {schema:"p196-sparse-four-final-author-packet-comparison-v1",status:"PASS_EXACT_SOURCE_API_AND_PACKET_BINDINGS",
  check_count:checks.length,checks,complete_called_records:called,
  inputs:{manifest:ctx.manifest.pin,index:ctx.packet_index.pin,handoff:ctx.handoff.pin,called_api:ctx.called.pin,
   prior_api:ctx.old_api.pin,helper_api:ctx.helper_api.pin,prior_source_index:ctx.old_index.pin},
  qualification:"The complete 189 prior API records are reused byte-for-byte from their already reviewed packet; original proofs were not rerun. All 18 generic/extension full declarations and type/body boundaries match exact whole source bytes. No native acceptance is inferred.",
  reviewer_invocations:{Lean:0,model:0,query:0,generator:0,extractor:0}};
}
