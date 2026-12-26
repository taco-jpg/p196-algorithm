const canonicalData = function C(x){return Array.isArray(x)?x.map(C):(x&&typeof x==="object")?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x;};
