function buildHighFifteenAudits(P,source,highFull,clusterFull){
 const parse=s=>{const blocks=P.assertionBlocks(s),names=[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);if(blocks.length!==names.length)throw Error("audit shape");return names.map((name,i)=>({qualified:name,assertion:blocks[i]}));};
 const high=parse(highFull),cluster=parse(clusterFull),seen=new Map(high.map(x=>[x.qualified,x.assertion]));
 const duplicates=cluster.filter(x=>seen.has(x.qualified));for(const x of duplicates)if(P.scanLean(x.assertion).trim()!==P.scanLean(seen.get(x.qualified)).trim())throw Error("inherited contract conflict");
 const missing=cluster.filter(x=>!seen.has(x.qualified));
 const ns=source.match(/^namespace (.+)$/m)[1],mod="P196."+ns;
 const own=[...source.matchAll(/^(def|theorem)\s+(\w+)/gm)].map(m=>P.apiDecl(source,m[2],"SOURCE"));
 const ownOpens=source.match(/^open .+$/gm).join("\n")+"\nopen "+ns;
 const ownTail=ownOpens+"\n\n"+own.map(d=>P.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n").join("\n");
 const missingOpens=[...new Set(clusterFull.match(/^open .+$/gm))].join("\n");
 const extra="\n\n"+missingOpens+"\n\n"+missing.map(x=>x.assertion+"\n\n#print axioms "+x.qualified+"\n").join("\n");
 return{public:"import "+mod+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+ownTail,
 full:"import "+mod+"\n"+highFull+extra+"\n\n"+ownTail,
 own_tail:ownTail,cluster_tail:extra,high_count:high.length,cluster_count:cluster.length,
 duplicate_qualified:duplicates.map(x=>x.qualified),added_qualified:missing.map(x=>x.qualified)};
}