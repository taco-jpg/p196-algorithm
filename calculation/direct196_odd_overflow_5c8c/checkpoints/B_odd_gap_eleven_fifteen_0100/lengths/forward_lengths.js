function encodeFifteenDelta(old,now,m,h) {
 if(old.length!==now.length)throw Error("delta width");
 const chunks=[];let out="",previous=0,last=-1,run=0,changes=0,added=0,removed=0;
 function byte(b){out+=b.toString(16).padStart(2,"0");if(out.length===8192){chunks.push(out);out="";}}
 function integer(n){do{const b=n%128;n=Math.floor(n/128);byte(b+(n?128:0));}while(n);}
 function flush(){if(run){integer(last);integer(run);}}
 for(let i=0;i<now.length;i++){let x=old[i]^now[i];while(x){const bit=31-Math.clz32(x&-x),v=8*i+bit,d=v-previous;previous=v;changes++;if((now[i]>>bit)&1)added++;else removed++;if(d===last)run++;else{flush();last=d;run=1;}x&=x-1;}}
 flush();if(out)chunks.push(out);
 return{h,m,baseM:m-2,ambientBytes:now.length,changes,added,removed,encoding:"unsigned-varint-rle-differences-hex",data:chunks.join("")};
}
function replayFifteenDelta(old,record) {
 if(old.length!==record.ambientBytes||record.encoding!=="unsigned-varint-rle-differences-hex"||record.data.length%2)throw Error("delta framing");
 const bits=old.slice();let at=0,v=0,n=0,added=0,removed=0;
 function integer(){let value=0,multiplier=1;for(;;){if(at>=record.data.length)throw Error("partial varint");const b=parseInt(record.data.slice(at,at+2),16);at+=2;if(!Number.isInteger(b))throw Error("hex byte");value+=(b%128)*multiplier;if(b<128)return value;multiplier*=128;if(!Number.isSafeInteger(multiplier))throw Error("large varint");}}
 while(at<record.data.length){const d=integer(),count=integer();if(count<1)throw Error("empty run");for(let j=0;j<count;j++){v+=d;if(v>=8*bits.length)throw Error("delta outside universe");const b=v>>3,mask=1<<(v&7);if(bits[b]&mask)removed++;else added++;bits[b]^=mask;n++;}}
 if(n!==record.changes||added!==record.added||removed!==record.removed)throw Error("delta counters");
 return bits;
}
function exactByteEqual(a,b){if(a.length!==b.length)return false;for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false;return true;}

async function advanceFifteenLengths(base,extra,index13,T14,index14,T15,coaccess,acceptance,progress,limit,onProgress) {
 const B=makeTwelveBitTools(),good=B.unhex(coaccess.bitsHex),deltas=[];
 let even=B.unhex(progress.evenHex),odd=B.unhex(progress.oddHex);
 for(let m=progress.lastM+1;m<=limit&&!progress.complete;m++){
  const before=(m-1)%2===0?even:odd,prior=m%2===0?even:odd;
  const step=advanceFifteenArrays(base,extra,index13,T14,index14,T15,good,before);
  const delta=encodeFifteenDelta(prior,step.bits,m,T15.h);
  if(!exactByteEqual(replayFifteenDelta(prior,delta),step.bits))throw Error("full delta inverse "+m);
  const hits=acceptance.entries.filter(a=>B.has(step.bits,a.vertex)),previous=progress.counts[progress.counts.length-1];
  const row={m,columns:m+2,states:step.states,arcs:step.arcs,accepting:hits.length,terminalPaths:hits.reduce((n,a)=>n+a.paths.length,0),deltaChanges:delta.changes,deltaAdded:delta.added,deltaRemoved:delta.removed,equalTwoBack:m>=7&&delta.changes===0};
  progress.counts.push(row);deltas.push([m,JSON.stringify(delta)+"\n"]);progress.lastM=m;
  if(m%2===0)even=step.bits;else odd=step.bits;
  if(row.equalTwoBack&&previous.equalTwoBack){progress.period={fromM:m-3,period:2,detectedAtM:m};progress.complete=true;}
  if(onProgress)await onProgress(row);
 }
 progress.evenHex=B.hex(even);progress.oddHex=B.hex(odd);
 return{progress,deltas};
}
