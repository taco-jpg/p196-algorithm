function guardedFifteenInitial(base,extra,index13,T14,index14,T15,entries,good){
 const B=makeTwelveBitTools(),id9=new Map(base.states.map((s,i)=>[s.join(","),i])),bits=new Uint8Array(Math.ceil(index14.ids.length*T15.count/8));let guarded=0,projectionRejected=0,coaccessRejected=0,unique=0;const selected=[];
 const p=extra.p,q=extra.q,T12={count:p?40:4,offset:p?68:64},T13={count:q?40:4,offset:q?68:64};
 for(const [codes,rawWeight,guardedWeight]of entries){if(BigInt(guardedWeight)<=0n)continue;guarded++;const id=id9.get(codes.slice(0,9).join(","));if(id===undefined){projectionRejected++;continue;}const v11=16*id+4*(codes[9]-64)+codes[10]-64,v13=T13.count*(T12.count*v11+codes[11]-T12.offset)+codes[12]-T13.offset,ix13=index13.index(v13);if(ix13<0){projectionRejected++;continue;}const old14=ix13*T14.count+codes[13]-T14.offset,ix14=index14.index(old14);if(ix14<0){projectionRejected++;continue;}const vertex=ix14*T15.count+codes[14]-T15.offset;if(!B.has(good,vertex)){coaccessRejected++;continue;}if(B.add(bits,vertex))unique++;selected.push({vertex,codes,rawWeight,guardedWeight});}
 return{m:5,columns:7,guarded,projectionRejected,coaccessRejected,unique,selected,bits};
}
