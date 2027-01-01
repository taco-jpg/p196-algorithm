function(raw,run,head){
 const p="root95:r173:",m={exports:{}};new Function("module",load(p+"HashHelper"))(m);const{H,U}=m.exports,canon=eval("("+load(p+"CanonicalJSON")+")"),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),same=(a,b)=>canon(a)===canon(b);
 const records=[];for(const line of raw.split("\n")){const at=line.indexOf("P196_RAW_EVIDENCE_V1 ");if(at<0)continue;const tail=line.slice(at+21).trim();if(!tail.startsWith("{"))continue;records.push(JSON.parse(tail));}
 const begin=records.find(x=>x.kind==="begin"),end=records.find(x=>x.kind==="end");if(!begin||!end||records.some(x=>x.kind==="export_failed"))throw Error("incomplete original export");
 for(const x of[begin,end])if(x.repository!=="taco-jpg/p196-algorithm"||x.head!==head||String(x.run_id)!==String(run))throw Error("export identity mismatch");
 if(begin.scope!=="COMPLETE_ORIGINAL_FILE_INDEX")throw Error("incomplete scope");
 const fs=[],seen=new Set();let current=null;
 for(const r of records){if(r.kind==="file"){if(current)throw Error("unclosed file");if(r.ordinal!==fs.length||seen.has(r.path)||r.path.includes("..")||!/^[A-Za-z0-9_./-]+$/.test(r.path))throw Error("file identity");current={path:r.path,pin:r.pin,ordinal:r.ordinal,chunks:[]};seen.add(r.path);}
 else if(r.kind==="chunk"){if(!current||r.ordinal!==current.ordinal||r.index!==current.chunks.length)throw Error("chunk sequence");const b=U.b64decode(r.data);if(b.length!==r.raw_bytes||b.length>begin.chunk_raw_bytes)throw Error("chunk extent");current.chunks.push(r.data);}
 else if(r.kind==="file_end"){if(!current||r.ordinal!==current.ordinal||r.chunks!==current.chunks.length)throw Error("file end");const encoded=current.chunks.join(""),b=U.b64decode(encoded),actual={bytes:b.length,sha256:U.sha256(b),git_blob:U.gitBlob(b)};if(!same(actual,current.pin))throw Error("file pins "+current.path);const binary=current.path.endsWith(".olean");fs.push({path:current.path,pin:actual,encoding:binary?"base64":"utf-8",content:binary?encoded:U.utf8decode(b)});current=null;}}
 if(current||fs.length!==begin.file_count||fs.length!==end.file_count)throw Error("file count");
 const total=fs.reduce((n,f)=>n+f.pin.bytes,0);if(total!==begin.raw_bytes||total!==end.raw_bytes||total>begin.maximum_raw_bytes)throw Error("total extent");
 const rows=fs.map(f=>({path:f.path,...f.pin})),manifest=H(canon(rows));if(!same(manifest,begin.manifest_pin)||!same(manifest,end.manifest_pin))throw Error("original export manifest");
 const index=fs.find(f=>f.path==="FILE_INDEX.json");if(!index)throw Error("missing original index");const expected=JSON.parse(index.content),observed=Object.fromEntries(fs.filter(f=>f.path!=="FILE_INDEX.json").map(f=>[f.path,f.pin]));if(!same(expected,observed))throw Error("original index extent");
 const results=fs.filter(f=>/targets\/[^/]+\/RESULT\.json$/.test(f.path)).map(f=>({path:f.path,pin:f.pin,...JSON.parse(f.content)}));
 return {schema:"ROOT95_RECOVERED_ORIGINAL_EVIDENCE_V1",run,head,begin,end,files:fs,results,original_index:index.pin,original_log:H(raw),original_log_content:raw,complete:true,qualification:"Original raw evidence recovered literally; no proof acceptance is inferred by this transport parser."};
}