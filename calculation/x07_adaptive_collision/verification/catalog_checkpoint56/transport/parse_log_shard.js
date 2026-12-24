function parseCatalogLogShard(log,index,hash){
 const fail=m=>{throw new Error(m);};let header=null,end=null;const records=[];
 for(const line of log.split(/\r?\n/)){
   const hi=line.indexOf("P196_CATALOG_EXPORT_SHARD_HEADER "),ei=line.indexOf("P196_CATALOG_EXPORT_SHARD_END "),ri=line.indexOf("P196_RECOVERY_EXPORT_");
   if(hi>=0){if(header||records.length||end)fail("Repeated/misordered header");header=JSON.parse(line.slice(hi+"P196_CATALOG_EXPORT_SHARD_HEADER ".length));}
   else if(ei>=0){if(!header||end)fail("Repeated/misordered end");end=JSON.parse(line.slice(ei+"P196_CATALOG_EXPORT_SHARD_END ".length));}
   else if(ri>=0){if(!header||end)fail("Record outside shard");records.push(line.slice(ri)+"\n");}
 }
 if(!header||!end||JSON.stringify(header)!==JSON.stringify(end))fail("Incomplete shard");
 if(header.schema!=="p196-catalog-export-log-shard-v1"||header.status!=="PASS_EXACT_COMPLETED_EXPORT_LOG_SLICE"||header.index!==index||header.count!==32)fail("Shard identity mismatch");
 if(header.source_commit!=="e8ce9d45e79c8b41bbcbc55fad7331d7fedc57ba"||header.export_run_id!==51623939090||header.original_export_artifact_sha256!=="88534b02b934d9c6f588eea2e39914a5f590a70688775970f70d38817fd341f7")fail("Provenance mismatch");
 for(const k of ["catalog_invocations","Lean_invocations","test_invocations","Git_writes"])if(header[k]!==0)fail("Action mismatch");
 if(header.start_line!==Math.floor(header.full_log_lines*index/32)||header.end_line!==Math.floor(header.full_log_lines*(index+1)/32)||records.length!==header.end_line-header.start_line)fail("Range mismatch");
 const part=records.join("");
 if(/[^\x00-\x7f]/.test(part)||part.length!==header.slice_bytes||hash(part)!==header.slice_sha256||part.length>1536*1024)fail("Slice digest mismatch");
 return {receipt:header,text:part};
}
