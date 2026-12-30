export default function backwardSaved(data) {
  const labels=[7,8,9,10,17,18], pairs=[[10,2],[10,4],[10,5],[10,7],[14,10],[14,11],[14,12]], pairKey=p=>p.join(","), key=q=>q.join(",");
  const allowed=new Set(pairs.map(pairKey)), results=[], edgeRows=[];
  for(const U of labels){
    let next=new Map(data.records.find(r=>r.U===U&&r.phase===53).rows.filter(q=>allowed.has(pairKey(q.slice(1,3)))).map(q=>[key(q),new Set([pairKey(q.slice(1,3))])]));
    results.push({U,phase:53,rows:[...next].map(([q,ps])=>({row:q.split(",").map(Number),terminal_pairs:[...ps].sort().map(p=>p.split(",").map(Number))}))});
    for(let phase=52;phase>=36;phase--){
      const cur=new Map();
      for(const e of data.edges.filter(x=>x.U===U&&x.phase===phase)){
        const ps=next.get(key(e.target));if(!ps)continue;
        const k=key(e.source);if(!cur.has(k))cur.set(k,new Set());for(const p of ps)cur.get(k).add(p);
        edgeRows.push({...e,terminal_pairs:[...ps].sort().map(p=>p.split(",").map(Number))});
      }
      results.push({U,phase,rows:[...cur].sort((a,b)=>a[0].localeCompare(b[0])).map(([q,ps])=>({row:q.split(",").map(Number),terminal_pairs:[...ps].sort().map(p=>p.split(",").map(Number))}))});next=cur;
    }
  }
  return {schema:"p196.494839.saved-u36-backward-ancestry.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY_NO_TRANSITION_RECOMPUTATION",parent_data:"89d8b9a92abd15bfdd554f457f2990db3c2d40db",parent_sha256:"a00dd14e6a3a0db55c5e89d10ef0dcef020777c63f470faa17ff6cc1a8012165",allowed_pairs:pairs,records:results.sort((a,b)=>a.U-b.U||a.phase-b.phase),edges:edgeRows.sort((a,b)=>a.U-b.U||a.phase-b.phase)};
};
