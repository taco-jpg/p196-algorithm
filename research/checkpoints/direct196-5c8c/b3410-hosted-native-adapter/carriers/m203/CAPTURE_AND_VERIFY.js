function captureM203(H){
 const manifest=JSON.parse(load("root_external972_provider_table")), selected=manifest.rows.filter(r=>r.object_transport.kind==="ordinary_git_file");
 if(selected.length!==5)throw Error("Not fixed five");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",records=[],bodies=[];
 const base="research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203";
 for(const row of selected){
  const route=row.object_transport,pin=route.raw_pin,z=load("root_m203_file_"+pin.git_blob);
  if(z.encoding!=="base64"||z.sha!==pin.git_blob)throw Error("Authorized binary metadata mismatch");
  const s=z.content.replace(/[\r\n\t ]/g,"");if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");
  const raw=new Uint8Array(pin.bytes);let at=0;
  for(let k=0;k<s.length;k+=4){const v=(alphabet.indexOf(s[k])<<18)|(alphabet.indexOf(s[k+1])<<12)|((s[k+2]==="="?0:alphabet.indexOf(s[k+2]))<<6)|(s[k+3]==="="?0:alphabet.indexOf(s[k+3]));raw[at++]=(v>>16)&255;if(s[k+2]!=="=")raw[at++]=(v>>8)&255;if(s[k+3]!=="=")raw[at++]=v&255;}
  const header=H.utf8("blob "+raw.length+"\0"),gitInput=new Uint8Array(header.length+raw.length);gitInput.set(header);gitInput.set(raw,header.length);
  if(at!==pin.bytes||H.sha256bytes(raw)!==pin.sha256||H.sha1bytes(gitInput)!==pin.git_blob)throw Error("Raw triple identity mismatch "+row.module);
  const chunks=[];for(let k=0;k<raw.length;k+=3){const v=(raw[k]<<16)|((raw[k+1]??0)<<8)|(raw[k+2]??0);chunks.push(alphabet[(v>>18)&63],alphabet[(v>>12)&63],k+1<raw.length?alphabet[(v>>6)&63]:"=",k+2<raw.length?alphabet[v&63]:"=");}
  const encoded=chunks.join("");if(encoded!==s)throw Error("Noncanonical base64");const parts=[];
  for(let k=0;k<encoded.length;k+=262144){const text=encoded.slice(k,k+262144),order=parts.length+1,path=base+"/"+pin.git_blob+".part-"+String(order).padStart(4,"0")+".b64.txt",p=H.fingerprint(text);parts.push({order,path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1});bodies.push({path,content:text,pin:p});}
  const whole=H.fingerprint(encoded);
  records.push({module:row.module,original_repository:route.repository,original_ref:route.ref,original_path:route.path,original_raw_pin:pin,accepted_selected_record:row.selected_record,canonical_text:{encoding:"base64",whitespace:"none",terminal_newline:false,bytes:whole.bytes,sha256:whole.sha256,git_blob:whole.git_blob_sha1,parts},capture:{tool:"github.fetch_file",encoding:"base64",metadata_sha:z.sha,raw_byte_count_verified:true,raw_sha256_verified:true,raw_git_blob_sha1_verified:true,canonical_round_trip_verified:true,provider_compile:0,provider_replay:0}});
 }
 const out={schema:"p196-fixed-five-m203-original-object-canonical-text-capture-v1",status:"EXACT_ORIGINAL_BINARY_BYTES_CAPTURED_AND_TRIPLE_VERIFIED",selected_provider_manifest:H.fingerprint(load("root_external972_provider_table")),fixed_modules:5,original_raw_bytes:records.reduce((n,r)=>n+r.original_raw_pin.bytes,0),canonical_text_bytes:records.reduce((n,r)=>n+r.canonical_text.bytes,0),text_parts:bodies.length,records,qualification:"Transport re-encoding of five existing admitted objects only. Original129-provider records, categories, source bytes and accepted object identities remain unchanged. No compiler or proof replay performed. No new mathematical credit."};
 store("root_m203_canonical_capture",out);store("root_m203_canonical_capture_text",JSON.stringify(out,null,2)+"\n");store("root_m203_canonical_bodies",bodies);return {modules:out.fixed_modules,raw:out.original_raw_bytes,text:out.canonical_text_bytes,parts:bodies.length,manifest:H.fingerprint(load("root_m203_canonical_capture_text"))};
}
