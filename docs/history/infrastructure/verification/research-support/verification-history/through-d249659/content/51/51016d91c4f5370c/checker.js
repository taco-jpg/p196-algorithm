return function(inputs,H) {
 const checks=[]; const C=(id,ok,detail)=>checks.push({id,ok:!!ok,detail});
 const parse=s=>[...s.matchAll(/\.node\s+(\d+)\s+\[([0-9,\s]+)\]\s+(\d+)\s/g)].map(m=>({key:Number(m[1]),word:m[2].split(",").map(Number),rank:Number(m[3])}));
 const seeds=[[2,1,11,3,1,9,9],[2,1,11,3,2,0,0],[2,1,11,4,3,0,0]];
 for(const [name,count] of [["original31",31],["range123",123]]) {
  const rows=parse(inputs[name]);
  C(name+"_SOURCE",H.pin(inputs[name]).git_blob===inputs.pins[name],H.pin(inputs[name]));
  C(name+"_ROWS",rows.length===count,rows.length);
  C(name+"_KEYS",new Set(rows.map(r=>r.key)).size===count,count);
  C(name+"_ENCODING",rows.every(r=>r.key===r.word.reduce((z,x)=>19*z+x,1)),"literal key identity");
  for(const word of seeds) { const key=word.reduce((z,x)=>19*z+x,1);C(name+"_"+word.join("_"),!rows.some(r=>r.key===key),{word,key}); }
 }
 C("SOURCE_NO_INVERSE_CALL",!inputs.source.includes("fastPrefixPredecessors")&&!inputs.source.includes("checkRow"),"lookup only");
 C("SOURCE_NO_HOLE",!/(?:\bsorry\b|\badmit\b|\baxiom\b|native_decide)/.test(inputs.source),"ordinary decide only");
 C("THREE_LITERAL_IMAGES",seeds.every(w=>inputs.source.includes("["+w.join(",")+"]")),"exact full seven keys");
 C("SOURCE_AUDITS",(inputs.source.match(/^#print axioms /gm)||[]).length===3,"3");
 C("FULL_AUDITS",(inputs.full.match(/^#print axioms /gm)||[]).length===3,"3");
 C("IMPORTED_EVENTS",(inputs.imported.match(/^#(?:check|print axioms) /gm)||[]).length===6,"6");
 return {status:"SOURCE_ONLY_UNCOMPILED",checked:checks.length,failed:checks.filter(c=>!c.ok).length,checks,native:0,inverse_replay:0,graph_generation:0};
};
