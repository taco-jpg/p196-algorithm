function extractSavedNativeSampleLiterals(files,oldHeads){
 const negatives=[],edges=[],old=new Map(oldHeads.filter(x=>x.provenance==="twenty").map(x=>[x.index,x]));
 const parseWord=s=>{const m=/^⟨(\[[^\]]*\]), (none|some \d+)⟩$/.exec(s.trim());if(!m)throw Error("unsupported literal word "+s);return{pairs:JSON.parse(m[1]),center:m[2]==="none"?null:Number(m[2].slice(5))};};
 const valid=w=>Array.isArray(w.pairs)&&w.pairs.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&(w.center===null||(Number.isInteger(w.center)&&w.center>=0&&w.center<=18&&w.center%2===0));
 for(const[name,f]of Object.entries(files).sort(([a],[b])=>a.localeCompare(b))){
  if(!f.verified)throw Error("unverified exact source "+name);
  if(name.startsWith("Negative")){
   const decl=[...f.raw.matchAll(/^def (row\d+) : NegativeWitness := ([^\n]+)$/gm)];
   for(const m of decl){let w,alias=null;const inline=/^⟨(⟨\[[^\]]*\], (?:none|some \d+)⟩),/.exec(m[2]);if(inline)w=parseWord(inline[1]);else{const r=/^TwentyStateLowerBound\.certificate\.negative ⟨(\d+), by decide⟩$/.exec(m[2]);if(!r||!old.has(Number(r[1])))throw Error("unresolved saved negative "+name+"."+m[1]);const x=old.get(Number(r[1]));w={pairs:x.pairs,center:x.center};alias={old_twenty_negative_index:x.index};}
    const prefix=f.raw.slice(0,m.index),im=/\/-- Saved negative index (\d+)\. -\/\s*$/.exec(prefix);if(!im)throw Error("missing exact saved index");
    if(!valid(w))throw Error("bad finite alphabet");negatives.push({...w,index:Number(im[1]),source_file:name,definition:m[1],source_git:f.pin.git_blob,source_sha256:f.pin.sha256,alias});
   }
  } else if(name.startsWith("Edges")){
   for(const m of f.raw.matchAll(/^def (edge\d+) : Word × Word := \((⟨\[[^\]]*\], (?:none|some \d+)⟩), (⟨\[[^\]]*\], (?:none|some \d+)⟩)\)$/gm)){
    const prefix=f.raw.slice(0,m.index),im=/\/-- Saved implication index (\d+)\. -\/\s*$/.exec(prefix);if(!im)throw Error("missing exact edge index");
    const input=parseWord(m[2]),output=parseWord(m[3]);if(!valid(input)||!valid(output))throw Error("bad edge alphabet");
    edges.push({input,output,index:Number(im[1]),source_file:name,definition:m[1],source_git:f.pin.git_blob,source_sha256:f.pin.sha256,provenance:"existing NativeSamples physical edge source; theorem not replayed"});
   }
  }
 }
 negatives.sort((a,b)=>a.index-b.index);edges.sort((a,b)=>a.index-b.index);
 if(negatives.length!==1491||negatives.some((x,i)=>x.index!==i)||edges.length!==877||edges.some((x,i)=>x.index!==i))throw Error("catalog completeness differs from exact saved 1491/877 declarations");
 const negSet=new Set(negatives.map(w=>JSON.stringify([w.pairs,w.center])));
 const edgeSet=new Set(edges.map(e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center])));
 return{schema:"saved-native-sample-literal-extraction-v1",negatives,edges,counts:{negative_declarations:negatives.length,unique_negative_words:negSet.size,old_twenty_aliases:negatives.filter(x=>x.alias).length,edge_declarations:edges.length,unique_edges:edgeSet.size},scope:"Exact source literals and direct old-data alias resolution only. No old sample proof, validator, transducer or trajectory is executed."};
}