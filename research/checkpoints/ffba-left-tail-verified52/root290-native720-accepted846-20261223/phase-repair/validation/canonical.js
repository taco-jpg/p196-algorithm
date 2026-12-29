function canonical(v){const walk=x=>Array.isArray(x)?x.map(walk):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,walk(x[k])])):x;return JSON.stringify(walk(v),null,2)+"\n";}

