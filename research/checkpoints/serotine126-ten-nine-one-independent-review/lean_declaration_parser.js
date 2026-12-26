function leanDeclarations(text){const ms=Array.from(text.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm));return ms.map((m,i)=>{const stop=i+1<ms.length?ms[i+1].index:text.indexOf("#print axioms",m.index),end=stop<0?text.length:stop,raw=text.slice(m.index,end),sep=raw.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw,header:raw.slice(0,sep),body:raw.slice(sep)};});}

