function sourceDeclarationSpans(source){
 const starts=[...source.matchAll(/^(private\s+)?(def|theorem|lemma|abbrev)\s+([^\s(:]+)/gm)];
 return starts.map((m,i)=>{let end=i+1<starts.length?starts[i+1].index:source.length;const tail=source.slice(m.index,end),boundary=tail.search(/^#print axioms|^end\s/m);if(boundary>=0)end=m.index+boundary;const complete=source.slice(m.index,end).trimEnd()+"\n";return{name:m[3],kind:m[2],visibility:m[1]?"private":"public",start:m.index,complete};});
}
