function sameProfileIncomingControl() {
  const a=[8,4,9,9,9,9,9,14,17,9,11,16];
  const columns=[...a,18,...a.slice().reverse()];
  const digits=Array(25).fill(0);
  for(let i=0;i<12;i++){digits[i]=Math.floor(columns[i]/2);digits[24-i]=columns[i]-digits[i];}
  digits[12]=9;
  const number=ds=>ds.reduceRight((n,x)=>10n*n+BigInt(x),0n);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const paired=n=>{const d=n.toString().split("").reverse().map(Number);return d.map((v,i)=>v+d[d.length-1-i]);};
  const I=number(digits), H=I+reverse(I), G=H+reverse(H);
  return {I:String(I),H:String(H),G:String(G),I_columns:columns,H_columns:paired(H),
    mod3:[I,H,G].map(n=>Number(n%3n)),mod9:[I,H,G].map(n=>Number(n%9n)),
    mod11:[I,H,G].map(n=>Number(n%11n))};
}
