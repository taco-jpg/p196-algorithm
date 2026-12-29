function sumExactDecimals(a,b){
 if(!/^\d+(?:\.\d+)?$/.test(a)||!/^\d+(?:\.\d+)?$/.test(b))throw Error("Expected nonnegative exact decimals");
 const [ai,af=""]=a.split("."),[bi,bf=""]=b.split("."),p=Math.max(af.length,bf.length),scale=10n**BigInt(p);
 const n=BigInt(ai)*scale+BigInt(af.padEnd(p,"0")||"0")+BigInt(bi)*scale+BigInt(bf.padEnd(p,"0")||"0");
 return p?String(n/scale)+"."+String(n%scale).padStart(p,"0"):String(n);
}
