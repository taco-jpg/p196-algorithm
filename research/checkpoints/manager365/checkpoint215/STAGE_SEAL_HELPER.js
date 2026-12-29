return async function sealStage215(C,tools,load,store){
 const a=Function(load(C.adapterKey))()(tools,load,store),q=s=>"'"+s.replace(/'/g,"'\"'\"'")+"'",key=C.slot;
 let meta=load(key+"CaptureMeta");
 if(!meta){
  const r=await tools.exec_command({cmd:"python STANDALONE_STAGE_CAPTURE.py "+q(C.B)+" "+q(C.stage),workdir:C.B,shell:"/bin/bash",login:false,max_output_tokens:1200});
  store(key+"CaptureTransport",r);if(r.exit_code!==0)throw Error("Capture failed: "+r.output);
  meta=JSON.parse(r.output);store(key+"CaptureMeta",meta);
 }
 let raw=load(key+"CompleteRaw");
 if(!raw){
  const specs=[];for(let s=0;s<meta.identity.bytes;s+=200000)specs.push({offset:s,length:Math.min(200000,meta.identity.bytes-s)});
  const rs=await Promise.allSettled(specs.map(p=>tools.exec_command({cmd:"python -c "+q("import sys;f=open(sys.argv[1],'rb');f.seek(int(sys.argv[2]));sys.stdout.write(f.read(int(sys.argv[3])).decode('ascii'))")+" "+q(meta.path)+" "+p.offset+" "+p.length,workdir:"/",shell:"/bin/bash",login:false,max_output_tokens:180000})));
  const parts=[];for(let i=0;i<rs.length;i++){const r=rs[i];if(r.status!=="fulfilled"||r.value.exit_code!==0||r.value.output.length!==specs[i].length)throw Error("Capture chunk failure "+i);parts.push(r.value.output);}
  raw=parts.join("");a.check(a.identity(raw).git_blob===meta.identity.git_blob,"Whole original capsule mismatch");store(key+"CompleteRaw",raw);
 }
 const c=JSON.parse(raw),r=c.original_stage_result;a.check(r&&["PASS","FAILED"].includes(r.status),"Original terminated stage required");store(key+"Complete",c);
 let pub=load(key+"CompletePub");if(!pub){pub=await a.publishCarrier(raw,C.label+" complete");store(key+"CompletePub",pub);}
 let resultPub=load(key+"ResultPub");if(!resultPub){
  const x=await tools.exec_command({cmd:"cat "+q(C.B+"/attempts/"+C.stage+"/RESULT.json"),workdir:"/",shell:"/bin/bash",login:false,max_output_tokens:20000});a.check(x.exit_code===0&&a.identity(x.output).git_blob===c.record_identities["RESULT.json"].git_blob,"Original RESULT read mismatch");resultPub=await a.publish(x.output,C.label+" original RESULT");store(key+"ResultPub",resultPub);
 }
 let terminal=load(key+"TerminalPub");if(!terminal){terminal=await a.publish(JSON.stringify({schema:"p196-root769-stage-terminal215",stage:C.stage,terminal:true,responses:load(C.transportKey)},null,2)+"\n",C.label+" terminal");store(key+"TerminalPub",terminal);}
 let index=load(key+"CompleteIndex");if(!index){index=await a.updateIndex(load(C.ACTPubKey),{kind:"STAGE_ORIGINALS_COMPLETE",stage_id:C.stage,complete:pub,terminal_transport:terminal,stage_result:c.record_identities["RESULT.json"],status:r.status});store(key+"CompleteIndex",index);}
 let ack=load(key+"ACK");
 if(!ack){
  const previous=C.previousACKKey?a.identity(load(C.previousACKKey).raw):null;
  const v={schema:"p196-root365-durable-stage-ack-v1",node:c.node.module,stage_id:C.stage,ordinal:C.ordinal,global_ACT:a.identity(load(C.ACTKey)),stage_authorization:a.identity(load(C.authorityKey).raw),plan:c.plan,previous_ack:previous,capsule:pub,durable_index_receipt:index,record_identities:c.record_identities,products:r.output_products,stage_status:r.status,cumulative_active_seconds:r.cumulative_active_seconds,cumulative_cleanup_seconds:r.cumulative_cleanup_seconds};
  const t=JSON.stringify(v,null,2)+"\n";ack={raw:t,pub:await a.publish(t,C.label+" ACK"),value:v};store(key+"ACK",ack);
 }
 let ai=load(key+"ACKIndex");if(!ai){ai=await a.updateIndex(load(C.ACTPubKey),{kind:"STAGE_ACK",stage_id:C.stage,ack:ack.pub,original_stage_result:c.record_identities["RESULT.json"]});store(key+"ACKIndex",ai);}
 if(!load(key+"ACKInstalled")){
  const payload={B:C.B,stage:C.stage,raw:ack.raw,pub:JSON.stringify(ack.pub,null,2)+"\n"};
  const py="import pathlib,json,sys\nv=json.loads(sys.argv[1]);p=pathlib.Path(v['B'])/'stage_acknowledgements';p.mkdir(exist_ok=True)\nfor n,t in [(v['stage']+'.json',v['raw']),(v['stage']+'.publication.json',v['pub'])]:\n f=p/n\n if f.exists(): assert f.read_text()==t\n else:f.write_text(t)\nprint('Exact acknowledged originals installed')";
  const ins=await tools.exec_command({cmd:"python -c "+q(py)+" "+q(JSON.stringify(payload)),workdir:"/",shell:"/bin/bash",login:false,max_output_tokens:300});a.check(ins.exit_code===0,"ACK install failed");store(key+"ACKInstalled",ins);
 }
 return {stage:C.stage,status:r.status,active:r.active_seconds,cumulative_active:r.cumulative_active_seconds,cumulative_cleanup:r.cumulative_cleanup_seconds,complete:pub,result:resultPub,ACK:ack.pub,index:ai};
}