function materializeNative33ControlInput(map,rawByBlob,H){
 const json=new Set(map.json_documents);
 const wrap=(pin,parse)=>{const raw=rawByBlob[pin.git_blob];if(typeof raw!=="string"||!H.equal(H.textPin(raw),pin))throw Error("Whole immutable input "+pin.git_blob);const w={pin,raw};if(parse)w.data=JSON.parse(raw);return w;};
 const d={};
 for(const [key,pin]of Object.entries(map.documents))d[key]=wrap(pin,json.has(key));
 d.authority_checkpoint=map.authority_checkpoint;d.source_checkpoint=map.source_checkpoint;d.expected_counts=map.expected_counts;
 d.targets=map.targets.map(t=>{const x={...t};for(const key of ["source","driver","API","peer","closure"])x[key]=wrap(t[key],["API","peer","closure"].includes(key));return x;});
 d.closures=Object.fromEntries(Object.entries(map.closures).map(([key,pin])=>[key,wrap(pin,true)]));
 d.current_qualifications=map.current_qualifications.map(pin=>wrap(pin,true));return d;
}
