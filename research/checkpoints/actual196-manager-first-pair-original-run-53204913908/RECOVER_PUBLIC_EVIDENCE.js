function(raw,run,head){
 const p="root95:r173:",hm={exports:{}};new Function("module",load(p+"HashHelper"))(hm);const{H,U}=hm.exports,canon=eval("("+load(p+"CanonicalJSON")+")");
 const marker="P196_PUBLIC_EVIDENCE_V1 ",rows=[];
 for(const line of raw.split("\n")){const at=line.indexOf(marker);if(at<0)continue;const wire=line.slice(at).replace(/\r$/,"");const tail=wire.slice(marker.length);if(tail.startsWith("{"))rows.push({wire:wire+"\n",data:JSON.parse(tail)});}
 if(rows.length<2||rows[0].data.event!=="BEGIN"||rows.at(-1).data.event!=="END"||rows.some(r=>r.data.event==="FAILED"))throw Error("complete public evidence bundle unavailable");
 const begin=rows[0].data,end=rows.at(-1).data,M=begin.manifest,id=begin.bundle_id;
 if(rows.filter(r=>r.data.event==="BEGIN").length!==1||rows.filter(r=>r.data.event==="END").length!==1||M.schema!=="p196-public-admitted-evidence-v1")throw Error("public bundle identity");
 if(H(canon(M)).sha256!==id||end.bundle_id!==id||end.manifest_sha256!==id||M.provider_file_exports!==0)throw Error("public manifest pin");
 if(M.file_count!==M.files.length||M.file_count<1||M.file_count>33||M.raw_chunk_bytes!==32768||M.maximum_wire_bundle_bytes!==16777216||M.maximum_record_bytes!==600000)throw Error("public bundle bounds");
 const before=rows.slice(0,-1).map(r=>r.wire).join(""),stream=H(before),wireBytes=stream.bytes+H(rows.at(-1).wire).bytes;
 if(stream.bytes!==end.wire_bytes_before_end||stream.sha256!==end.stream_sha256_before_end||wireBytes>M.maximum_wire_bundle_bytes)throw Error("public stream integrity");
 const chunks=rows.slice(1,-1);if(chunks.length!==M.total_chunks||end.chunks!==chunks.length||end.files!==M.file_count)throw Error("public chunk inventory");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function encode(b){const parts=[];let s="";for(let i=0;i<b.length;i+=3){const a=b[i],has1=i+1<b.length,has2=i+2<b.length,c=has1?b[i+1]:0,d=has2?b[i+2]:0;s+=alphabet[a>>>2]+alphabet[((a&3)<<4)|(c>>>4)]+(has1?alphabet[((c&15)<<2)|(d>>>6)]:"=")+(has2?alphabet[d&63]:"=");if(s.length>=16384){parts.push(s);s="";}}parts.push(s);return parts.join("");}
 const files=[],seen=new Set();let cursor=0,total=0;
 for(let i=0;i<M.files.length;i++){const f=M.files[i];if(f.file_index!==i||seen.has(f.path)||f.path.includes("..")||!/^[A-Za-z0-9_./-]+$/.test(f.path)||f.bytes<0||f.bytes>16777216||f.chunk_count!==Math.max(1,Math.ceil(f.bytes/32768)))throw Error("public file identity");seen.add(f.path);
  const bytes=new Uint8Array(f.bytes);let offset=0;
  for(let j=0;j<f.chunk_count;j++){const record=chunks[cursor++],c=record?.data;if(!c||c.event!=="CHUNK"||c.bundle_id!==id||c.file_index!==i||c.chunk_index!==j||c.chunk_count!==f.chunk_count||c.file_bytes!==f.bytes||c.file_sha256!==f.sha256||c.file_git_blob_sha1!==f.git_blob_sha1)throw Error("public chunk sequence");
   if(H(record.wire).bytes>M.maximum_record_bytes)throw Error("public record size");const b=U.b64decode(c.base64);if(b.length!==c.raw_bytes||b.length!==Math.min(32768,f.bytes-offset)||U.sha256(b)!==c.raw_sha256)throw Error("public chunk bytes");bytes.set(b,offset);offset+=b.length;
  }
  const actual={bytes:bytes.length,sha256:U.sha256(bytes),git_blob:U.gitBlob(bytes)};if(offset!==f.bytes||actual.sha256!==f.sha256||actual.git_blob!==f.git_blob_sha1)throw Error("public file hash "+f.path);
  const binary=f.path.endsWith(".olean");files.push({path:f.path,role:f.role,module:f.module,pin:actual,permissions:f.permissions,encoding:binary?"base64":"utf-8",content:binary?encode(bytes):U.utf8decode(bytes)});total+=f.bytes;
 }
 if(cursor!==chunks.length||total!==M.total_raw_bytes||total>16777216)throw Error("public raw extent");
 const rf=files.find(f=>f.role==="complete_public_receipt");if(!rf||rf.path!=="public/LEAN_VERIFICATION.redacted.json"||rf.pin.bytes!==M.public_receipt.bytes||rf.pin.sha256!==M.public_receipt.sha256||rf.pin.git_blob!==M.public_receipt.git_blob_sha1)throw Error("public receipt pin");
 const receipt=JSON.parse(rf.content),g=receipt.github;if(!g||g.GITHUB_REPOSITORY!=="taco-jpg/p196-algorithm"||g.GITHUB_SHA!==head||String(g.GITHUB_RUN_ID)!==String(run)||g.GITHUB_RUN_ATTEMPT!=="1")throw Error("actual public run identity");
 if(canon(receipt.target_order)!==canon(M.target_order)||canon(receipt.accepted_modules)!==canon(M.admitted_modules)||receipt.final_input_integrity_errors.length||receipt.runtime_inputs_unchanged!==true)throw Error("public final bindings");
 return{schema:"root95-recovered-public-admitted-evidence-v1",run,head,bundle_id:id,manifest:M,files,receipt,public_receipt:rf.pin,original_receipt:M.original_receipt,redactions:M.receipt_redactions,original_job_log:H(raw),original_job_log_content:raw,complete:true,qualification:"Exact finalized public export and file hashes recovered. Any signed-URL redactions remain explicit; original private receipt is not reconstructed. Mathematical acceptance requires separate exact-source, gate, axiom, object and final-input validation."};
}