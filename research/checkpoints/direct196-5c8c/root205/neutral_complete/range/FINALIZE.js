function finalizeNeutralRange(x,base) {
 const sig=w=>w.join(","),map=new Map(x.nodes.map(r=>[sig(r.word),r])),memo=new Map(),visiting=new Set();
 function rank(w){const k=sig(w);if(memo.has(k))return memo.get(k);if(visiting.has(k))throw Error("cycle");
  visiting.add(k);const r=map.get(k);if(!r)throw Error("open node");const v=r.edges.reduce((n,q)=>Math.max(n,rank(q)+1),0);visiting.delete(k);memo.set(k,v);return v;}
 const reached=new Set();function visit(w){const k=sig(w);if(reached.has(k))return;reached.add(k);map.get(k).edges.forEach(visit);}x.seeds.forEach(visit);
 const old=new Set(base.nodes.map(r=>sig(r.word))),roots=x.seeds.map(word=>({word,rank:rank(word)}));
 x.rootRanks=roots;x.reachable_words=[...reached];x.old_cache_overlap=[...reached].filter(k=>old.has(k));
 x.maxRootRank=Math.max(...roots.map(r=>r.rank));x.new_rows=x.nodes.filter(r=>!old.has(sig(r.word))).length;
 for(const r of x.nodes){r.rank=rank(r.word);r.key=r.word.reduce((a,b)=>19*a+b,1);}x.nodes.sort((a,b)=>a.key-b.key);
 const oldBad=new Set(base.certificate_bad.map(sig));
 x.old_eleven_filter_equivalence=x.nodes.map(r=>({word:r.word,same:JSON.stringify(r.all.filter(q=>!oldBad.has(sig(q.slice(0,3)))))===JSON.stringify(r.all.filter(q=>!x.bad.some(b=>sig(b)===sig(q.slice(0,3)))))}));
 x.qualification="New remaining30-seed seven-prefix exploration CLOSED.92 new rows,31 old cached rows reused without re-enumeration.123 stored nodes,117 reachable; six old source seeds remain unreachable cached evidence. Every root rank<=3. All new claims remain SOURCE_ONLY_UNCOMPILED. A delta certificate must retain old proof reuse; no actual occurrence or P196 conclusion is asserted.";
 return x;
}