export function enumerate() {
  const rows=[];
  for(let b=0;b<2;b++) for(let e=0;e<2;e++) for(let h=0;h<2;h++) {
    const y=3+9*h, solutions=[];
    for(let x=0;x<=18;x++) for(let a=0;a<2;a++) for(let c=0;c<2;c++)
      if(a===Math.floor((x+e)/10) && b===Math.floor((x+c)/10)
        && y+10*(a+b)===2*x+e+c) solutions.push({x,low5:a,far5:c});
    const expected={x:10*b+Math.floor((y-e)/2),low5:b,far5:(y-e)%2};
    const source=[4,9+5*e,15-e,1+4*b+10*e,expected.x],output=[9,9,10,3+9*b,y];
    const low=[0,0,e,1,e,b],far=[0,1,1,e,b,expected.far5];
    const cells=source.map((x,i)=>({
      i,x,output:output[i],low_in:low[i],low_out:low[i+1],far_in:far[i],far_out:far[i+1],
      range:x>=0&&x<=18,forward:low[i+1]===Math.floor((x+low[i])/10),
      reverse:far[i]===Math.floor((x+far[i+1])/10),
      emission:output[i]===(x+low[i])%10+(x+far[i+1])%10
    }));
    rows.push({b,e,h,y,solutions,expected,source,output,low,far,cells});
  }
  return {scope:"Exact local five-cell nongrowing equations only; no reflected whole-word lift or actual occurrence is inferred.",
    scanned_domains:{b:[0,1],e:[0,1],h:[0,1],x:[0,18],low5:[0,1],far5:[0,1]},rows};
}
