export function analyzeSaved(rows, manifest) {
  const stateFlags = r => {
    const [R,P,L,K,J,I,H,G] = JSON.parse(r.state);
    const high = P[0]===1 && P[1]===1 && L[1]===1 && R[2]+P[2]<9;
    const low = P[0]===0 && P[1]===0 && L[1]===0 && R[2]+P[2]>9;
    const three = P[2]<=4 && L[0]===1 && L[1]===1 && K[1]===1;
    const seven = P[2]===0 && L[0]===0 && L[1]===1 && K[0]===1 && K[1]===1 &&
      J[0]===0 && I[0]===1 && G[1]===1 && H[0]+H[2]<5;
    const generalizedSeven = P[2]<=4 && L[0]===0 && L[1]===1 && K[0]===1 && K[1]===1 &&
      J[0]===0 && I[0]===1 && G[1]===1 && H[0]+H[2]<5;
    return {high,low,three,seven,generalizedSeven,sum:R[2]+P[2]};
  };
  const scan = ids => {
    const rs = ids.map(index => ({index,...rows[index],...stateFlags(rows[index])}));
    return {total:rs.length,high_count:rs.filter(r=>r.high).length,low_count:rs.filter(r=>r.low).length,
      rejected:rs.filter(r=>r.high||r.low).map(r=>({index:r.index,depth:r.depth,mask:r.mask,sum:r.sum,kind:r.high?"high":"low"})),
      new_beyond_original_rules:rs.filter(r=>(r.high||r.low)&&!r.three&&!r.seven).map(r=>r.index),
      new_beyond_generalized_rules:rs.filter(r=>(r.high||r.low)&&!r.three&&!r.generalizedSeven).map(r=>r.index),
      union_with_generalized_rules:rs.filter(r=>r.high||r.low||r.three||r.generalizedSeven).map(r=>r.index)};
  };
  return {status:"SAVED_STATE_SCAN_SOURCE_LEMMAS_UNCOMPILED",original_queries:0,native_acceptance:false,
    all_unknown:scan(manifest.unknown_records),
    mask7_unknown:scan(manifest.unknown_records.filter(i=>rows[i].mask===7)),
    cut23_mask7:scan(manifest.boundary_records.filter(i=>rows[i].mask===7))};
}
