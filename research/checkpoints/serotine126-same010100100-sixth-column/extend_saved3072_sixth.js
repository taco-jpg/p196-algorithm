function extendSaved3072Sixth(records, fifths) {
  "use strict";
  if(records.length!==268 || fifths.length!==3072) throw new Error("original-counts");
  const clock=[0,1,0,1,0,0,1,0,0], stride=14, chunkRecords=65536;
  const chunks=[], rejects=Array(9).fill(0), perFifth=Array(3072).fill(0);
  const pairs=new Map(), fifthPairs=new Map(), joint=new Map();
  let tested=0, accepted=0, terminalRejected=0;
  const zs=new Uint8Array(10);
  for(let p=0;p<fifths.length;p++) {
    const f=fifths[p],r=records[f.saved_path_index],c=Array.from({length:9},(_,t)=>(f.fifth_cut_code>>>t)&1);
    if(f.index!==p || r.saved_index!==f.saved_path_index)throw new Error("original-identity");
    const low5=Array.from({length:9},(_,t)=>Math.floor((f.fifths[t]+r.low4[t])/10));
    const growthTerm=Array.from({length:9},(_,t)=>(f.fifths[t]+c[t])%10);
    const pair=[r.fourths[0],r.fourths[6]],pk=pair.join(",");
    if(!pairs.has(pk))pairs.set(pk,{pair,original_fifth_records:0,survivors:0,witness:null});
    pairs.get(pk).original_fifth_records++;
    const five=[r.fourths[0],f.fifths[0],r.fourths[6],f.fifths[6]],fk=five.join(",");
    if(!fifthPairs.has(fk))fifthPairs.set(fk,{tuple:five,original_fifth_records:0,survivors:0,witness:null});
    fifthPairs.get(fk).original_fifth_records++;
    for(let z0=0;z0<19;z0++)for(let code=0;code<512;code++) {
      tested++;zs[0]=z0;let z=z0,ok=true;
      for(let t=0;t<9;t++) {
        const e=(code>>>t)&1;
        if(Math.floor((z+e)/10)!==c[t]){rejects[t]++;ok=false;break;}
        z=clock[t]===0 ? (z+low5[t])%10+(z+e)%10 : (z+low5[t])%10+growthTerm[t];
        zs[t+1]=z;
      }
      if(!ok)continue;
      if(z>9){terminalRejected++;continue;}
      const id=(p*19+z0)*512+code,ci=Math.floor(accepted/chunkRecords),at=(accepted%chunkRecords)*stride;
      if(!chunks[ci])chunks[ci]=new Uint8Array(chunkRecords*stride);
      const chunk=chunks[ci];chunk[at]=id&255;chunk[at+1]=(id>>>8)&255;chunk[at+2]=(id>>>16)&255;chunk[at+3]=(id>>>24)&255;
      for(let t=0;t<10;t++)chunk[at+4+t]=zs[t];
      accepted++;perFifth[p]++;pairs.get(pk).survivors++;fifthPairs.get(fk).survivors++;
      const witness={id,fifth_record_index:p,original_fifth_encoded_id:f.encoded_fifth_id,saved_path_index:f.saved_path_index,initial_sixth:z0,new_boundary_code:code,sixths:Array.from(zs)};
      if(!pairs.get(pk).witness)pairs.get(pk).witness=witness;
      if(!fifthPairs.get(fk).witness)fifthPairs.get(fk).witness=witness;
      const tuple=[five[0],five[1],z0,five[2],five[3],zs[6]],key=tuple.join(",");
      if(!joint.has(key))joint.set(key,{tuple,count:0,witness});
      joint.get(key).count++;
    }
  }
  if(tested!==3072*19*512 || accepted+terminalRejected+rejects.reduce((a,b)=>a+b,0)!==tested)throw new Error("count-conservation");
  const packed=new Uint8Array(16+accepted*stride),put32=(at,n)=>{packed[at]=n&255;packed[at+1]=(n>>>8)&255;packed[at+2]=(n>>>16)&255;packed[at+3]=(n>>>24)&255;};
  for(let i=0;i<8;i++)packed[i]="P196F6V1".charCodeAt(i);put32(8,accepted);put32(12,stride);
  for(let i=0;i<chunks.length;i++)packed.set(chunks[i].subarray(0,Math.min(chunkRecords,accepted-i*chunkRecords)*stride),16+i*chunkRecords*stride);
  const compare=(a,b)=>{const aa=a.tuple??a.pair,bb=b.tuple??b.pair;for(let i=0;i<aa.length;i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return 0;};
  const pairList=Array.from(pairs.values()).sort(compare),fiveList=Array.from(fifthPairs.values()).sort(compare),projection=Array.from(joint.values()).sort(compare);
  return {summary:{status:"COMPUTATIONAL_SIXTH_EXTENSION_NOT_PHYSICAL_EXISTENCE",clock:"010100100",original_saved_fifth_records:3072,original_saved_fourth_paths:83,tested_assignments:tested,first_guard_rejections:rejects,terminal_sixth_rejections:terminalRejected,retained_extensions:accepted,retained_fifth_records:perFifth.filter(n=>n>0).length,retained_original_fourth_paths:new Set(fifths.filter((_,i)=>perFifth[i]>0).map(f=>f.saved_path_index)).size,old_fourth_pairs:pairList.length,retained_fourth_pairs:pairList.filter(p=>p.survivors>0).length,removed_fourth_pairs:pairList.filter(p=>!p.survivors).map(p=>p.pair),old_fifth_joint_pairs:fiveList.length,retained_fifth_joint_pairs:fiveList.filter(p=>p.survivors>0).length,removed_fifth_joint_pairs:fiveList.filter(p=>!p.survivors).map(p=>p.tuple),six_column_joint_pairs:projection.length,old_fourth_to_fifth_evaluations:0,accepted_proof_replays:0,native_commands:0,physical_realization_claim:false,original196_membership_claim:false,p196_resolved:false},pair_survivors:pairList,fifth_joint_survivors:fiveList,projection,per_fifth_survivors:perFifth,packed};
}
