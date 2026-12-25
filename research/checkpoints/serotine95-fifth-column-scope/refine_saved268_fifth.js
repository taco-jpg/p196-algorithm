function refineSaved268Fifth(records) {
  "use strict";
  const clock = [0,1,0,1,0,0,1,0,0];
  if (!Array.isArray(records) || records.length !== 268) throw new Error("expected268");
  const total = 268 * 19 * 512, stride = 14, header = 16;
  const packed = new Uint8Array(header + total * stride);
  const magic = "P196F5V1";
  for (let i=0;i<magic.length;i++) packed[i]=magic.charCodeAt(i);
  const put32 = (at, n) => {
    packed[at]=n&255; packed[at+1]=(n>>>8)&255;
    packed[at+2]=(n>>>16)&255; packed[at+3]=(n>>>24)&255;
  };
  put32(12,stride);
  const perPath = Array(268).fill(0), rejects = Array(9).fill(0);
  const initialCounts = Array(19).fill(0), sixthCounts = Array(19).fill(0);
  const joint = new Map(), oldPairs = new Map(), oldHistories = new Map();
  let evaluated=0, terminalRejected=0, accepted=0;
  const ys = new Uint8Array(10);
  for (let p=0;p<records.length;p++) {
    const row=records[p];
    if (row.saved_index!==p || row.fourths.length!==10 ||
        row.high4.length!==9 || row.low4.length!==9 ||
        row.fourths.some(x=>!Number.isInteger(x)||x<0||x>18) ||
        row.high4.some(x=>x!==0&&x!==1) || row.low4.some(x=>x!==0&&x!==1))
      throw new Error("invalid-saved-input-"+p);
    const pair=[row.fourths[0],row.fourths[6]], pairKey=pair.join(",");
    if (!oldPairs.has(pairKey)) oldPairs.set(pairKey,{pair,original_paths:[],survivors:0});
    oldPairs.get(pairKey).original_paths.push(p);
    const histKey=row.fourths.join(",");
    if (!oldHistories.has(histKey))
      oldHistories.set(histKey,{fourths:row.fourths.slice(),original_paths:[],survivors:0});
    oldHistories.get(histKey).original_paths.push(p);
    for (let y0=0;y0<19;y0++) for (let code=0;code<512;code++) {
      evaluated++;
      ys[0]=y0;
      let y=y0, ok=true;
      for (let t=0;t<9;t++) {
        const c=(code>>>t)&1;
        if (Math.floor((y+c)/10)!==row.high4[t]) {
          rejects[t]++; ok=false; break;
        }
        y = clock[t]===0 ?
          (y+row.low4[t])%10+(y+c)%10 :
          (y+row.low4[t])%10+(row.fourths[t]+row.high4[t])%10;
        if (y<0 || y>18 || !Number.isInteger(y)) throw new Error("fifth-bound");
        ys[t+1]=y;
      }
      if (!ok) continue;
      if (y>9) { terminalRejected++; continue; }
      const id=(p*19+y0)*512+code, at=header+accepted*stride;
      put32(at,id);
      for (let t=0;t<10;t++) packed[at+4+t]=ys[t];
      accepted++; perPath[p]++; initialCounts[y0]++; sixthCounts[ys[6]]++;
      oldPairs.get(pairKey).survivors++; oldHistories.get(histKey).survivors++;
      const tuple=[row.fourths[0],y0,row.fourths[6],ys[6]], key=tuple.join(",");
      if (!joint.has(key)) {
        joint.set(key,{
          tuple,
          initial_prefix:[7,4,9,tuple[0],tuple[1]],
          sixth_prefix:[11,9,9,tuple[2],tuple[3]],
          count:0,
          witness:{
            encoded_id:id,
            saved_path_index:p,
            initial_fifth:y0,
            new_boundary_code:code,
            new_boundaries:Array.from({length:9},(_,t)=>(code>>>t)&1),
            fifths:Array.from(ys)
          }
        });
      }
      joint.get(key).count++;
    }
  }
  if (evaluated!==total ||
      accepted+terminalRejected+rejects.reduce((a,b)=>a+b,0)!==evaluated)
    throw new Error("count-conservation");
  put32(8,accepted);
  const compare=(a,b)=>{for(let i=0;i<a.tuple.length;i++)if(a.tuple[i]!==b.tuple[i])return a.tuple[i]-b.tuple[i];return 0;};
  const pairs=Array.from(oldPairs.values()).sort((a,b)=>a.pair[0]-b.pair[0]||a.pair[1]-b.pair[1]);
  const histories=Array.from(oldHistories.values());
  const projection=Array.from(joint.values()).sort(compare);
  return {
    summary:{
      status:"COMPUTATIONAL_NECESSARY_FIFTH_REFINEMENT_NOT_PHYSICAL_EXISTENCE",
      clock:"010100100", original_saved_paths:268,
      evaluated_assignments:evaluated, first_high_cut_rejections:rejects,
      terminal_fifth_rejections:terminalRejected, retained_extensions:accepted,
      retained_original_paths:perPath.filter(n=>n>0).length,
      removed_original_path_ids:perPath.flatMap((n,i)=>n===0?[i]:[]),
      original_fourth_histories:histories.length,
      retained_fourth_histories:histories.filter(x=>x.survivors>0).length,
      removed_fourth_histories:histories.filter(x=>x.survivors===0),
      original_fourth_pairs:pairs.length,
      retained_fourth_pairs:pairs.filter(x=>x.survivors>0).length,
      removed_fourth_pairs:pairs.filter(x=>x.survivors===0).map(x=>x.pair),
      exact_joint_initial_sixth_prefix_pairs:projection.length,
      initial_fifth_support:initialCounts.flatMap((n,i)=>n?[i]:[]),
      sixth_fifth_support:sixthCounts.flatMap((n,i)=>n?[i]:[]),
      per_original_path_survivors:perPath,
      original_fourth_pair_survivors:pairs,
      old_path_regenerations:0, native_commands:0,
      physical_realization_claimed:false, p196_resolved:false
    },
    projection,
    packed_records:packed.slice(0,header+accepted*stride)
  };
}
