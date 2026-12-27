function regions(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));}
