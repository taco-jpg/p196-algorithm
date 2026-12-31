function checkCatalogDecoder(source, hashes) {
 const decode=new Function(source+"\nreturn decodeCatalogLogs;")(), checks=[];
 const need=(ok,name)=>{checks.push({name,passed:!!ok});if(!ok)throw new Error(name);};
 const pin=b=>{const p=hashes.pin(b);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.blob};};
 const b64=b=>{const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<b.length;i+=3){const v=(b[i]<<16)|((b[i+1]||0)<<8)|(b[i+2]||0);s+=chars[(v>>>18)&63]+chars[(v>>>12)&63]+(i+1<b.length?chars[(v>>>6)&63]:"=")+(i+2<b.length?chars[v&63]:"=");}return s;};
 const bytes=s=>Uint8Array.from(s,c=>c.charCodeAt(0));
 const expected={run_id:123,run_attempt:1,commit:"a".repeat(40),declared_outputs:["docs/catalog/sources.json"]};
 function stream(codes=[256,65,66,258,260,257],raw=bytes("ABABABA")){
  const transport=Uint8Array.from(codes.flatMap(n=>[n>>>8,n&255])),encoded=b64(transport);
  const index={schema:"p196.catalog-carriers.v1",run_id:123,run_attempt:1,commit:expected.commit,entries:[{id:0,path:"generated_files/docs/catalog/sources.json",raw:pin(raw),codec:"LZW16_BE_CLEAR256_END257",transport:pin(transport),encoded_bytes:encoded.length,chunks:1}],omitted:[],all_changed_output_paths:["docs/catalog/sources.json"],max_raw_bytes:128*1024*1024,max_transport_bytes:16*1024*1024,chunk_characters:12000,proof_actions:0,provider_binary_reads:0,ref_mutations:0};
  const body=JSON.stringify(index,null,2)+"\n",p=pin(body);
  return[{tag:"BEGIN",index:p,index_base64:b64(bytes(body))},{tag:"CHUNK",index_git:p.git_blob,file:0,part:0,parts:1,ascii_sha256:hashes.pin(encoded).sha256,data:encoded},{tag:"END",index:p,files:1,chunks:1,transport_bytes:transport.length,omitted_files:0}];
 }
 const log=frames=>frames.map(f=>"2026-12-23T00:00:00Z P196_MAINTENANCE_BULK_V1 "+JSON.stringify(f)).join("\n");
 const good=stream(),got=decode(log(good),expected,hashes);
 need(String.fromCharCode(...got.files["generated_files/docs/catalog/sources.json"])==="ABABABA","Known LZW KwKwK sequence decoded");
 need(got.all_changed_outputs_recovered===true,"Complete output identity and terminal accepted");
 const rejects=(name,frames=good,context=expected)=>{let failed=false;try{decode(log(frames),context,hashes);}catch(e){failed=true;}need(failed,name);};
 rejects("Wrong commit rejected",good,{...expected,commit:"b".repeat(40)});
 rejects("Wrong run rejected",good,{...expected,run_id:124});
 rejects("Wrong attempt rejected",good,{...expected,run_attempt:2});
 rejects("Missing terminal rejected",good.slice(0,-1));
 rejects("Duplicate boundary rejected",[good[0],...good]);
 rejects("Wrong chunk index rejected",[good[0],{...good[1],part:1},good[2]]);
 rejects("Changed chunk body rejected",[good[0],{...good[1],data:"AAAA"},good[2]]);
 rejects("Unknown LZW code rejected",stream([256,65,777,257],bytes("AB")));
 rejects("Missing LZW END rejected",stream([256,65],bytes("A")));
 rejects("Bytes after LZW END rejected",stream([256,65,257,65],bytes("A")));
 rejects("Decoded length overflow rejected",stream([256,65,66,258,260,257],bytes("A")));
 rejects("Unknown path rejected",good,{...expected,declared_outputs:["docs/other.json"]});
 return{schema:"p196.catalog-decoder.synthetic-checks.v1",status:"PASS",passed:checks.length,failed:0,checks,qualification:"Executed pure JavaScript fixtures only; no artifact or maintenance/native result is claimed."};
}
