function extendSavedIncomingRows(graph) {
  const results = [];
  for (const fourth of [10,11,14]) {
    const key = [1,7,15,fourth].join(",");
    const prior = graph[key];
    if (!prior || prior.rows.some(r => r.carry !== 1)) throw Error("Unexpected prior row");
    const rows = [];
    for (const port of prior.rows) for (let x=0;x<=18;x++) for(let nextBack=0;nextBack<=1;nextBack++) {
      if (Math.floor((x+nextBack)/10)!==port.back[4]) continue;
      const emitted = (x+port.low[4])%10+(port.source[3]+port.back[4])%10;
      rows.push({target:[1,7,15,fourth,emitted],source:port.source.concat(x),growth:1,low:port.low.concat(Math.floor((x+port.low[4])/10)),back:port.back.concat(nextBack)});
    }
    const values = Array.from(new Set(rows.map(r=>r.target[4]))).sort((a,b)=>a-b);
    const lower=Math.max(0,fourth-10),upper=fourth+1;
    if (rows.some(r=>r.target[4]<lower||r.target[4]>upper)) throw Error("Proposed bound failed");
    results.push({fourth,prior_rows:prior.rows.length,rows,values,lower,upper,all_bounds:true});
  }
  return {status:"COMPUTATIONAL_NECESSARY_LOCAL_INCOMING_FIFTH",input_commit:"b3a359f5b1acb8ea31f224e944833b01e69bb4f6",scope:"One new coordinate on each saved local source row; no old predecessor query, no whole-word sufficiency or future-history claim.",results};
}
