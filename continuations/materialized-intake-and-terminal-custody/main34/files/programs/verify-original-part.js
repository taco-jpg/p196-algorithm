return function(H,text,partDescriptor,bodyIndex){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 ck("whole-part-identity",same(H.pin(text),partDescriptor.identity));
 const P=JSON.parse(text),expected=bodyIndex.records.filter(r=>r.part_index===partDescriptor.index),seen=new Set();
 ck("part-schema",P.schema==="p196.Main34.complete-original-bodies.v1"&&P.part_index===partDescriptor.index&&P.base==="9b8209e865bf78c5108dc6fa548de3c27adde983"&&P.head==="7f5b07e918a796f320152df49987aa22bf8cdeca");
 ck("part-record-domain",P.records.length===partDescriptor.records&&expected.length===P.records.length);
 for(let i=0;i<P.records.length;i++){const r=P.records[i],e=expected[i],actual=H.pin(r.complete_utf8);ck("record-full:"+i,same(actual,r.identity)&&same(actual,e?.identity));ck("record-index:"+i,e?.index===r.index&&!seen.has(r.index));seen.add(r.index);const {complete_utf8,...metadata}=r,{part_index,...em}=e||{};ck("record-metadata:"+i,JSON.stringify(metadata)===JSON.stringify(em));if(r.expected_identity)ck("published-original-expectation:"+i,same(actual,r.expected_identity));}
 ck("part-original-byte-sum",P.records.reduce((n,r)=>n+r.identity.bytes,0)===partDescriptor.original_bytes);
 return {schema:"p196.Main34.streamed-whole-part-verification.v1",part:partDescriptor,whole_part:H.pin(text),records:P.records.map(r=>({index:r.index,identity:r.identity})),checks,total:checks.length,failed:checks.filter(r=>!r.pass),scope:"Literal original UTF8 body verification; encoded binary transports are not decoded."};
};