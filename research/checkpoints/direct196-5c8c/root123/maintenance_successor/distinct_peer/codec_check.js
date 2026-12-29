function reviewCatalogCodec120(decoderSource,integrity) {
 const H={...integrity,pin:x=>integrity.pin(typeof x==="string"?x:Array.from(x))};
 const decode=new Function(decoderSource+"\nreturn decodeCatalogLogs;")(),checks=[];
 const need=(ok,id)=>{checks.push({id,passed:!!ok});if(!ok)throw Error(id);};
 const pin=x=>{const p=H.pin(x);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.blob};};
 const utf8=s=>Uint8Array.from(H.utf8(s));
 const b64=a=>{const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const v=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);s+=abc[(v>>>18)&63]+abc[(v>>>12)&63]+(i+1<a.length?abc[(v>>>6)&63]:"=")+(i+2<a.length?abc[v&63]:"=");}return s;};
 function encode(a){
  let dict=new Map(Array.from({length:256},(_,j)=>[String.fromCharCode(j),j])),next=258,w="",codes=[256],resets=0;
  for(const n of a){const c=String.fromCharCode(n),wc=w+c;if(dict.has(wc)){w=wc;continue;}codes.push(dict.get(w));if(next<65536)dict.set(wc,next++);else{codes.push(256);dict=new Map(Array.from({length:256},(_,j)=>[String.fromCharCode(j),j]));next=258;resets++;}w=c;}
  if(w)codes.push(dict.get(w));codes.push(257);return {bytes:Uint8Array.from(codes.flatMap(n=>[n>>>8,n&255])),resets};
 }
 const expected={run_id:120123,run_attempt:1,commit:"a".repeat(40),declared_outputs:["docs/catalog/sources.json","docs/catalog/summary.json"]};
 const clone=x=>JSON.parse(JSON.stringify(x));
 function pack(items,omitted=[]){
  let chunks=[],entries=[],total=0;
  for(const it of items){const raw=it.raw,transport=it.carrier||((it.codec||"RAW")==="RAW"?raw:encode(raw).bytes),text=b64(transport),pieces=[];
   for(let n=0;n<text.length;n+=12000)pieces.push(text.slice(n,n+12000));
   const row={id:entries.length,path:it.path,raw:pin(raw),codec:it.codec||"RAW",transport:pin(transport),encoded_bytes:text.length,chunks:pieces.length};entries.push(row);chunks.push(pieces);total+=transport.length;}
  const changed=[...items,...omitted].filter(x=>x.path.startsWith("generated_files/")).map(x=>x.path.slice(16)).sort();
  const index={schema:"p196.catalog-carriers.v1",run_id:expected.run_id,run_attempt:1,commit:expected.commit,entries,omitted,all_changed_output_paths:changed,max_raw_bytes:128*1024*1024,max_transport_bytes:16*1024*1024,chunk_characters:12000,proof_actions:0,provider_binary_reads:0,ref_mutations:0};
  const raw=utf8(JSON.stringify(index,null,2)+"\n"),id=pin(raw),frames=[{tag:"BEGIN",index:id,index_base64:b64(raw)}];let count=0;
  for(let i=0;i<entries.length;i++)for(let part=0;part<chunks[i].length;part++){const data=chunks[i][part];frames.push({tag:"CHUNK",index_git:id.git_blob,file:i,part,parts:chunks[i].length,ascii_sha256:H.pin(data).sha256,data});count++;}
  frames.push({tag:"END",index:id,files:entries.length,chunks:count,transport_bytes:total,omitted_files:omitted.length});return frames;
 }
 const log=fs=>fs.map(f=>"2026-01-01T00:00:00Z P196_MAINTENANCE_BULK_V1 "+JSON.stringify(f)).join("\n");
 const call=(f,e=expected)=>decode(log(f),e,H);
 const reject=(id,frames,e=expected)=>{let thrown=false;try{call(frames,e);}catch(err){thrown=true;}need(thrown,id);};
 const path="generated_files/docs/catalog/sources.json",raw=utf8("ABABABA");
 const good=pack([{path,raw,codec:"LZW16_BE_CLEAR256_END257"}]),got=call(good);
 need(pin(got.files[path]).sha256===pin(raw).sha256&&got.all_changed_outputs_recovered,"lzw.known.KwKwK");
 const empty=call(pack([{path,raw:new Uint8Array(),codec:"RAW"}]));
 need(empty.files[path].length===0&&empty.all_changed_outputs_recovered,"raw.empty.zero.chunks");
 const unicode=utf8('{"text":"λ 中文 😀"}\n');
 need(pin(call(pack([{path,raw:unicode}])).files[path]).sha256===pin(unicode).sha256,"raw.utf8.exact");
 const multiple=call(pack([{path,raw:unicode},{path:"generated_files/docs/catalog/summary.json",raw},{path:"generated.diff",raw:utf8("diff --git a/b b/b\n")}]));
 need(Object.keys(multiple.files).length===3&&multiple.all_changed_outputs_recovered,"multiple.output.and.diff");
 const omitted={path,raw:pin(raw),codec:"RAW",transport:pin(raw),reason:"fixture omitted"};
 const incomplete=call(pack([], [omitted]));
 need(!incomplete.all_changed_outputs_recovered&&Object.keys(incomplete.files).length===0,"omission.never.claimed.recovered");
 let state=123456789;const large=Uint8Array.from({length:180000},()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state>>>24;});
 const encoded=encode(large);need(encoded.resets>0,"encoder.dictionary.reset.reached");
 const big=pack([{path,raw:large,codec:"LZW16_BE_CLEAR256_END257",carrier:encoded.bytes}]);
 need(pin(call(big).files[path]).sha256===pin(large).sha256,"decoder.multichunk.dictionary.reset");
 reject("wrong.run",good,{...expected,run_id:1});
 reject("wrong.attempt",good,{...expected,run_attempt:2});
 reject("wrong.commit",good,{...expected,commit:"b".repeat(40)});
 reject("missing.END",good.slice(0,-1));
 reject("duplicate.BEGIN",[good[0],...good]);
 let x=clone(good);x[1].part++;reject("wrong.chunk.sequence",x);
 x=clone(good);x[1].data="AAAA";reject("chunk.tamper",x);
 x=clone(good);x.at(-1).transport_bytes++;reject("terminal.total.tamper",x);
 x=clone(big);[x[1],x[2]]=[x[2],x[1]];reject("multichunk.reorder",x);
 x=clone(big);x.splice(2,1);reject("multichunk.truncation",x);
 reject("unknown.output.path",good,{...expected,declared_outputs:[]});
 reject("supplier.path",pack([{path:"new_raw_objects/old_supplier.olean",raw}]));
 reject("unknown.codec",pack([{path,raw,codec:"UNSUPPORTED",carrier:raw}]));
 const codes=c=>Uint8Array.from(c.flatMap(n=>[n>>>8,n&255]));
 reject("missing.initial.CLEAR",pack([{path,raw:utf8("A"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([65,257])}]));
 reject("unknown.dictionary.code",pack([{path,raw:utf8("AB"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([256,65,777,257])}]));
 reject("missing.LZW.END",pack([{path,raw:utf8("A"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([256,65])}]));
 reject("bytes.after.LZW.END",pack([{path,raw:utf8("A"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([256,65,257,65])}]));
 reject("decoded.length.overflow",pack([{path,raw:utf8("A"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([256,65,66,257])}]));
 reject("decoded.length.underflow",pack([{path,raw:utf8("AA"),codec:"LZW16_BE_CLEAR256_END257",carrier:codes([256,65,257])}]));
 return {schema:"p196.root120.independent-catalog-codec-fixtures.v1",status:"PASS",passed:checks.length,failed:0,checks,reset_fixture:{raw_bytes:large.length,transport_bytes:encoded.bytes.length,dictionary_resets:encoded.resets,frames:big.length},qualification:"Pure JavaScript synthetic transport validation. The encoder is an independent transcription of the reviewed fixed-width algorithm. No Python exporter, real Actions artifact, maintenance command, provider byte or native proof was executed or acquired."};
}
