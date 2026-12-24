function buildRegularPointInput(probe) {
  const r=probe.r, horizon=probe.steps;
  const T=n=>n+BigInt(n.toString().split("").reverse().join(""));
  const seed=11n*10n**BigInt(r)*(10n**BigInt(r+2)-1n);
  let n=seed;
  for(let t=0;t<16;t++)n=T(n);
  if(n.toString()!==probe.initialDigits.slice().reverse().join(""))throw Error("phase16 mismatch");
  let gap=[8,r];const rows=[];
  let point=null;
  for(let h=0;h<=horizon;h++){
    const d=n.toString().split("").reverse().map(Number);
    const q=d.map((x,i)=>x+d[d.length-1-i]);
    rows.push({h,time:16+h,n:n.toString(),width:d.length,gap:gap.slice()});
    if(h===horizon)break;
    const expected=probe.trace[h];
    if(expected.width!==q.length||JSON.stringify(expected.gap)!==JSON.stringify(gap))throw Error("source trace mismatch");
    const carries=[0];for(const x of q)carries.push(Math.floor((x+carries.at(-1))/10));
    const growth=carries.at(-1);
    const nextGap=growth?[gap[0]+1,gap[1]]:[gap[0]+carries[gap[0]],gap[1]-carries[q.length-gap[1]]];
    if(JSON.stringify(nextGap)!==JSON.stringify(expected.nextGap))throw Error("gap trace mismatch");
    const successor=T(n),nextDigits=successor.toString().split("").reverse().map(Number);
    if(h===horizon-1)point={...expected,sourceInteger:n.toString(),targetInteger:successor.toString(),sourceDigits:d,targetDigits:nextDigits,sourceColumns:q,targetColumns:nextDigits.map((x,i)=>x+nextDigits[nextDigits.length-1-i]),carries};
    n=successor;gap=nextGap;
  }
  return {status:"COMPUTATIONAL_INPUT_ONLY_LEAN_CERTIFICATE_PENDING",r,point_h:horizon-1,seed:seed.toString(),rows,point,source_provenance:"Exact phase16 formula and ordinary reverse-and-add; passive-padding reduction of an identified table obstruction.",no_universal_budget_claim:true,P196_decided:false};
}
if (typeof module !== 'undefined') module.exports={buildRegularPointInput};
