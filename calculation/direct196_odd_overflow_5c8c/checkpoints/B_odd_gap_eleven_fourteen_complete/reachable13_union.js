function reachableThirteenUnion(progress,readDelta){
 const B=makeTwelveBitTools(),n=progress.evenHex.length/2,parity=[new Uint8Array(n),new Uint8Array(n)],union=new Uint8Array(n),checks=[];
 for(let m=4;m<=progress.lastM;m++){const bits=parity[m%2];applyStoredDelta(B,bits,JSON.parse(readDelta(m)));let count=0;B.each(bits,()=>count++);const saved=progress.counts.find(x=>x.m===m);if(count!==saved.states)throw Error("frontier count "+m);for(let i=0;i<n;i++)union[i]|=bits[i];checks.push({m,states:count});}
 if(B.hex(parity[0])!==progress.evenHex||B.hex(parity[1])!==progress.oddHex)throw Error("final parity mismatch");
 let vertices=0;B.each(union,()=>vertices++);return{vertices,ambient:8*n,bitsHex:B.hex(union),checks,complete:progress.complete,period:progress.period};
}

