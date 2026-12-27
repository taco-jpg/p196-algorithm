function encodeParityDeltaStreaming(old,now,m,branch){
 let prev=0,last=-1,run=0,changes=0,added=0,removed=0,chunk="";const chunks=[];
 function byte(b){chunk+=b.toString(16).padStart(2,"0");if(chunk.length>=8192){chunks.push(chunk);chunk="";}}
 function varint(n){do{const b=n%128;n=Math.floor(n/128);byte(b+(n?128:0));}while(n);}
 function flush(){if(run){varint(last);varint(run);}}
 for(let i=0;i<now.length;i++){let x=old[i]^now[i];while(x){const bit=31-Math.clz32(x&-x),v=8*i+bit,gap=v-prev;prev=v;changes++;if((now[i]>>bit)&1)added++;else removed++;if(gap===last)run++;else{flush();last=gap;run=1;}x&=x-1;}}
 flush();if(chunk)chunks.push(chunk);
 return{branch,m,baseM:m-2,ambientBytes:now.length,changes,added,removed,encoding:"unsigned-varint-rle-differences-hex",data:chunks.join("")};
}
async function fifteenLengths(base,extra,index13,T14,index14,T15,coaccess,terminal,progress,limit,saveDelta,onProgress){
 const B=makeTwelveBitTools(),good=B.unhex(coaccess.bitsHex),branch=""+extra.p+extra.q+T14.h+T15.h;let even=B.unhex(progress.evenHex),odd=B.unhex(progress.oddHex),last=Date.now();
 for(let m=progress.lastM+1;m<=limit&&!progress.complete;m++){
  const before=(m-1)%2===0?even:odd,prior=m%2===0?even:odd,step=advanceFifteenArrays(base,extra,index13,T14,index14,T15,good,before),d=encodeParityDeltaStreaming(prior,step.bits,m,branch),hits=terminal.entries.filter(a=>B.has(step.bits,a.vertex)),previous=progress.counts.at(-1);
  await saveDelta(m,JSON.stringify(d)+"\n");const row={m,states:step.states,arcs:step.arcs,accepting:hits.length,terminalPaths:hits.reduce((n,a)=>n+a.paths.length,0),deltaChanges:d.changes,deltaAdded:d.added,deltaRemoved:d.removed,equalTwoBack:m>=7&&d.changes===0};progress.counts.push(row);progress.lastM=m;if(m%2===0)even=step.bits;else odd=step.bits;
  if(row.equalTwoBack&&previous.equalTwoBack){progress.period={fromM:m-3,period:2,detectedAtM:m};progress.complete=true;}
  if(Date.now()-last>20000){if(onProgress)await onProgress({branch,...row});last=Date.now();}
 }
 progress.evenHex=B.hex(even);progress.oddHex=B.hex(odd);return progress;
}

