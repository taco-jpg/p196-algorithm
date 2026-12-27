function shortSymmetricCentres(length){
 const out=[];if(length===0)return[[]];if(length===1){for(let b=0;b<=18;b+=2)out.push([b]);return out;}if(length===2){for(let a=0;a<=18;a++)out.push([a,a]);return out;}if(length===3){for(let a=0;a<=18;a++)for(let b=0;b<=18;b+=2)out.push([a,b,a]);return out;}throw Error("unsupported centre length");
}
function transformShortCentre(code,growth,centre){
 let carry=Math.floor(code%4/2);const high=code%2,delay=Math.floor((code%64)/4)-1,digits=[];for(const q of centre){digits.push((q+carry)%10);carry=Math.floor((q+carry)/10);}if(carry!==high)return null;if(growth){if(delay<0||delay>9)return null;digits.push(delay);}return digits.map((x,i)=>x+digits[digits.length-1-i]);
}
function fifteenTerminals(index14,neutral,T12,T13,T14,T15,A11raw,A12raw,A13,A14,N9){
 const map13=new Map(A13.entries.map(e=>[e.vertex,e])),A11=new Map(A11raw.map(e=>[e.vertex,e])),A12=new Map(A12raw.entries.map(e=>[e.vertex,e])),entries=[];let considered=0,unreachable14=0,baseCentreChecks=0;
 for(const e14 of A14.entries){const ix=index14.index(e14.vertex);if(ix<0){unreachable14++;continue;}const e13=map13.get(e14.base13);
 for(let c=0;c<T15.count;c++){const paths=[];e14.paths.forEach((p14,fourteenPath)=>{const cl=closeThirteen(e13,e13.paths[p14.thirteenPath],neutral,T12,T13,A11,A12,N9),a=T14.table[e14.vertex%T14.count][cl.firstInputs[12]][p14.firstChoice],b=T14.table[a.next][cl.lastInputs[12]][p14.secondChoice],centre14=T14.h?[a.input,a.input]:[a.input,b.input,a.input];
 const centre13=[cl.firstInputs[12],cl.lastInputs[12],cl.firstInputs[12]],got14=transformShortCentre(T14.offset+e14.vertex%T14.count,T14.h,centre14);if(JSON.stringify(got14)!==JSON.stringify(centre13))throw Error("base14 centre");baseCentreChecks++;
 for(const q of shortSymmetricCentres(centre14.length-T15.h)){considered++;const got=transformShortCentre(T15.offset+c,T15.h,q);if(got&&JSON.stringify(got)===JSON.stringify(centre14))paths.push({fourteenPath,oldestCentre:q,centre14});}
 });if(paths.length)entries.push({vertex:ix*T15.count+c,base14:e14.vertex,paths});}}
 return{p:T12.h,q:T13.h,h:T14.h,k:T15.h,entries,paths:entries.reduce((n,e)=>n+e.paths.length,0),considered,baseCentreChecks,unreachable14,commonCut:"m+2",complete:true};
}
