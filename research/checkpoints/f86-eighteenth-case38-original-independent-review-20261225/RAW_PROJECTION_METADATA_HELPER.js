function private38ProjectionMetadataOnly(log){
 const records=[];let initialTimestampOnlyCount=0;
 for(const line of log.split("\n")){
  if(/^\d{4}-\d{2}-\d{2}T\S+Z P196_EVIDENCE_JSON (\{.*\})$/.test(line))initialTimestampOnlyCount++;
  const match=line.match(/^\uFEFF?\d{4}-\d{2}-\d{2}T\S+Z P196_EVIDENCE_JSON (\{.*\})$/);
  if(match){const r=JSON.parse(match[1]);if(r.kind==="chunk")delete r.base64;records.push(r);}
 }
 const counts={};for(const r of records)counts[r.kind]=(counts[r.kind]||0)+1;
 return{schema:1,record_count:records.length,counts,complete:records.find(r=>r.kind==="complete"),file_records:records.filter(r=>r.kind==="file"),chunk_descriptors:records.filter(r=>r.kind==="chunk"),parsing_qualification:"Two original lines begin with U+FEFF before the timestamp. The bounded metadata parser accepts that exact optional leading marker; original bytes remain unchanged. No gzip or compact decoder was invoked.",initial_timestamp_only_count:initialTimestampOnlyCount};
}
