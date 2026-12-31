function decodeMaintenance(log,H) {
 const lines=log.split("\n").map(x=>x.replace(/^\d{4}-\d\d-\d\dT[0-9:.]+Z /,"").replace(/\r$/,""));
 const marker="TERMINAL_MAINTENANCE_RESULT ";const indices=lines.map((x,i)=>x.startsWith(marker)?i:-1).filter(i=>i>=0);
 if(indices.length!==1)throw Error("One actual result marker required");
 const start=indices[0];let depth=0,quoted=false,escape=false,seen=false,end=-1;const parts=[];
 for(let i=start;i<lines.length;i++){const line=i===start?lines[i].slice(marker.length):lines[i];parts.push(line);
  for(const c of line){if(escape){escape=false;continue;}if(quoted&&c==="\\"){escape=true;continue;}if(c==='"'){quoted=!quoted;continue;}if(!quoted){if(c==="{"){depth++;seen=true;}else if(c==="}")depth--;}}
  if(seen&&depth===0&&!quoted){end=i;break;}
 }
 if(end<0)throw Error("Incomplete actual result");
 const body=parts.join("\n")+"\n",object=JSON.parse(body);
 if(JSON.stringify(object,null,2)+"\n"!==body)throw Error("Unexpected result formatting");
 const tailAt=lines.indexOf("TERMINAL_MAINTENANCE_FAILURE_LOG_TAIL");
 let tail=null;
 if(tailAt>=0){const collected=[];for(let i=tailAt+1;i<lines.length;i++){if(lines[i].startsWith("##[error]Process completed with exit code"))break;collected.push(lines[i]);}tail=collected.join("\n");}
 return {result_body:body,result:object,result_pin:H.pin(body),failure_tail:tail,tail_pin:tail===null?null:H.pin(tail),generated_begin:lines.filter(x=>x.startsWith("TERMINAL_GENERATED_BEGIN ")),generated_chunk_count:lines.filter(x=>x.startsWith("TERMINAL_GENERATED_CHUNK ")).length,generated_end:lines.filter(x=>x.startsWith("TERMINAL_GENERATED_END ")),raw_log_pin:H.pin(log),qualification:"RESULT bytes are reconstructed from the timestamp-prefixed original decoded job log using the unchanged writer's exact JSON/newline format. The archive member has not yet been independently acquired. The failure log tail is explicitly partial if its declared complete log is larger."};
}
return decodeMaintenance;