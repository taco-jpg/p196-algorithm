function functionsIn(s){const matches=[...s.matchAll(/^def ([A-Za-z0-9_]+)\([^\n]*\):/gm)];return Object.fromEntries(matches.map((m,i)=>[m[1],s.slice(m.index,matches[i+1]?.index??s.length)]));}
