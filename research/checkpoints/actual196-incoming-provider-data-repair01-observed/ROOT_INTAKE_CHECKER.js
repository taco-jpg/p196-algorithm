function intakeOriginalProviderData(raw,H,B,ctx){
 const checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},eq=(a,b)=>H.canon(a)===H.canon(b),prefix="P196_ORIGINAL_PROVIDER_METADATA_V1 ",sp="P196_ORIGINAL_PROVIDER_STATUS_V1 ";
 const lines=raw.split("\n").filter(l=>l.includes(prefix)).map(l=>l.slice(l.indexOf(prefix)).replace(/\r$/,""));
 const frames=lines.map(l=>JSON.parse(l.slice(prefix.length))),meta=frames[0],done=frames.at(-1);
 C("complete unique META/DONE framing",meta?.kind==="META"&&done?.kind==="DONE"&&frames.filter(f=>f.kind==="META").length===1&&frames.filter(f=>f.kind==="DONE").length===1);
 C("fixed two document set",eq(meta.documents.map(d=>d.path),["CAPTURE.json","INVENTORY.json"])&&done.document_count===2&&done.prior_records===frames.length-1);
 C("same scope and bundle",frames.every(f=>f.scope===ctx.activation.scope&&f.bundle_id===meta.bundle_id));
 C("fixed archive set",eq(meta.archives,Object.keys(ctx.config.archives)));
 C("DATA-only completion",done.native_calls===0&&done.provider_calls===0&&done.git_writes===0&&done.component_admission===false);
 C("bounded wire",lines.every(l=>H.utf8(l+"\n").length<=65536)&&H.utf8(lines.join("\n")+"\n").length+16384<=4194304);
 let used=1;const docs={};
 for(const spec of meta.documents){
  const bytes=new Uint8Array(spec.bytes);let off=0;C("bounded document "+spec.path,spec.bytes>0&&spec.bytes<=2097152&&spec.parts===Math.ceil(spec.bytes/32768));
  for(let j=0;j<spec.parts;j++){const f=frames[used++],chunk=B.decode(f.base64);C("chunk framing "+spec.path+" "+j,f.kind==="PART"&&f.path===spec.path&&f.index===j&&f.offset===off&&chunk.length===f.bytes&&chunk.length<=32768);C("chunk hashes "+spec.path+" "+j,H.sha256bytes(chunk)===f.sha256&&H.sha1bytes([...H.utf8("blob "+chunk.length+"\0"),...chunk])===f.git_blob_sha1);bytes.set(chunk,off);off+=chunk.length;}
  const text=B.utf8(bytes),p=H.fingerprint(text);C("whole document "+spec.path,off===spec.bytes&&p.bytes===spec.bytes&&p.sha256===spec.sha256&&p.git_blob_sha1===spec.git_blob_sha1);docs[spec.path]={text,pin:p,value:JSON.parse(text)};
 }
 C("complete chunk partition",used===frames.length-1&&docs["INVENTORY.json"].pin.sha256===meta.bundle_id);
 const statusLines=raw.split("\n").filter(l=>l.includes(sp));C("one complete saved status",statusLines.length===1);
 const sf=JSON.parse(statusLines[0].slice(statusLines[0].indexOf(sp)+sp.length)),stext=B.utf8(B.decode(sf.base64)),pin=H.fingerprint(stext);
 C("exact saved status fingerprint",sf.kind==="STATUS"&&sf.scope===meta.scope&&sf.path==="CAPTURE_STATUS.json"&&pin.bytes===sf.bytes&&pin.sha256===sf.sha256&&pin.git_blob_sha1===sf.git_blob_sha1&&pin.bytes<=8192);
 const status=JSON.parse(stext),capture=docs["CAPTURE.json"].value,inventory=docs["INVENTORY.json"].value;
 C("successful four-archive twenty-object status",status.status==="PASS_COMPLETE_CAPTURE_AND_STDOUT"&&status.archives_completed===4&&status.objects_bound===20&&status.native_calls===0&&status.provider_calls===0&&status.component_admission===false&&status.bundle_id===meta.bundle_id&&status.wire_bytes===H.utf8(lines.join("\n")+"\n").length);
 C("status binds both full documents",eq(status.documents,meta.documents.map(({parts,...d})=>d)));
 C("actual head/run/attempt and reviewed code",capture.actual_head===ctx.head&&capture.actual_run_id===String(ctx.run)&&capture.actual_attempt==="1"&&capture.actual_job==="capture"&&eq(capture.worker,ctx.activation.approved_controller)&&eq(capture.workflow,ctx.activation.approved_workflow)&&eq(capture.current_review,ctx.activation.current_data_review));
 C("original selected routes and totals",eq(capture.archives,ctx.config.archives)&&eq(capture.totals,ctx.config.totals)&&eq(capture.fixed_route_packet,ctx.config.route_pin));
 C("zero mathematical activity",capture.status==="PASS_EXACT_ACCEPTED_BYTE_TRANSPORT_METADATA_ONLY"&&capture.native_calls===0&&capture.provider_calls===0&&capture.git_writes===0&&capture.mathematical_credit===0&&capture.component_admission===false);
 C("twenty unique expected modules",capture.objects.length===20&&new Set(capture.objects.map(r=>r.module)).size===20&&eq(capture.objects.map(r=>r.module),ctx.config.requested.map(r=>r.module)));
 for(let j=0;j<20;j++){const row=capture.objects[j],wanted=ctx.config.requested[j];C("accepted raw object "+wanted.module,row.raw_pin.bytes===wanted.expected_object.bytes&&row.raw_pin.sha256===wanted.expected_object.sha256&&/^[a-f0-9]{40}$/.test(row.raw_pin.git_blob_sha1));}
 C("no original mode invented",capture.original_native_filesystem_modes==="UNRECORDED_NOT_INFERRED_FROM_ZIP"&&capture.current_restoration_permissions===420);
 C("selected only decompression and no extraction",inventory.selected_only_decompressed===true&&inventory.unselected_payload_bytes_decompressed===0&&inventory.files_extracted===0&&inventory.native_calls===0&&inventory.provider_calls===0);
 return {schema:"p196-root-original-provider-data-intake-v1",status:"PASS_COMPLETE_ORIGINAL_PROVIDER_METADATA_DATA",checks,current_comparisons:checks.length,documents:docs,final_status:{text:stext,pin,value:status},bundle_id:meta.bundle_id};
}