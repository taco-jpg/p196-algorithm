return (v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);return x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])])):x;})(v),null,2)+"\n");
