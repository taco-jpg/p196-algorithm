function positionalStep(q){let s=0n,power=1n;for(const c of q){s+=BigInt(c)*power;power*=10n;}const ds=s.toString().split("").reverse().map(Number);return ds.map((v,j)=>v+ds[ds.length-1-j]);}
