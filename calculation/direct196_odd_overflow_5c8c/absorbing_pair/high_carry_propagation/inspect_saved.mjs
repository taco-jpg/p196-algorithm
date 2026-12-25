export function inspectSaved(records,cachedEntries) {
  const known=new Map(cachedEntries);
  const rows=records.map(r=>{
    const s=JSON.parse(r.state),p=s[1],l=s[2],k=s[3],j=s[4],i=s[5],h=s[6],g=s[7];
    const common=l[0]===0&&l[1]===1&&k[0]===1&&k[1]===1&&j[0]===0&&i[0]===1;
    const high_violation=j[1]!==0||i[1]!==0||h[1]!==0;
    const old_seven=common&&p[2]===0&&g[1]===1&&h[0]+h[2]<5;
    const generalized_seven=common&&p[2]<=4&&g[1]===1&&h[0]+h[2]<5;
    const original_zero_high=common&&p[2]===0&&high_violation;
    const generalized_zero_high=common&&p[2]<=4&&high_violation;
    const three=l[0]===1&&l[1]===1&&k[1]===1&&p[2]<5;
    return {...r,common,Pdelay:p[2],JIH_high:[j[1],i[1],h[1]],H_low_delay:h[0]+h[2],
      old_seven,generalized_seven,original_zero_high,generalized_zero_high,three,
      new_union:generalized_seven||generalized_zero_high,
      extra_beyond_old_rules:(generalized_seven||generalized_zero_high)&&!old_seven&&!three,
      known_outgoing:known.has(r.state)?known.get(r.state).length:null,
      port_pattern:JSON.stringify({P:p,L:l,K:k,J:j,I:i,H:h,G:g})};
  });
  function summarize(key) {
    const selected=rows.filter(r=>r[key]),by_depth={},by_delay={},by_JIH={},outgoing={unknown:0,zero:0,positive:0};
    for(const r of selected) {by_depth[r.depth]=(by_depth[r.depth]||0)+1;by_delay[r.Pdelay]=(by_delay[r.Pdelay]||0)+1;const q=r.JIH_high.join(",");by_JIH[q]=(by_JIH[q]||0)+1;outgoing[r.known_outgoing===null?"unknown":r.known_outgoing===0?"zero":"positive"]++;}
    return {count:selected.length,by_depth,by_delay,by_JIH,outgoing};
  }
  const patternMap=new Map();
  for(const r of rows.filter(r=>!r.new_union&&!r.three)){const key=r.port_pattern;if(!patternMap.has(key))patternMap.set(key,{ports:JSON.parse(key),count:0});patternMap.get(key).count++;}
  return {total:rows.length,common:rows.filter(r=>r.common).length,
    summaries:Object.fromEntries(["old_seven","generalized_seven","original_zero_high","generalized_zero_high","three","new_union","extra_beyond_old_rules"].map(k=>[k,summarize(k)])),
    surviving_port_patterns:[...patternMap.values()],records:rows};
}
