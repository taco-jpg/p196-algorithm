function buildAttachmentAudits(P,source,clusterFull,jointFull) {
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const own=[...source.matchAll(/^(def|theorem)\s+(\w+)/gm)].map(m=>P.apiDecl(source,m[2],"SOURCE"));
 const ns=source.match(/^namespace (.+)$/m)[1],mod="P196."+ns;
 const opens=source.match(/^open .+$/gm).join("\n")+"\nopen "+ns;
 const ownTail=opens+"\n\n"+own.map(d=>P.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n").join("\n");
 const publicAudit="import "+mod+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+ownTail;
 const base=P.assertionBlocks(clusterFull),supplier=P.assertionBlocks(jointFull);
 const qs=[...jointFull.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const present=new Set(base.map(norm));
 const missing=supplier.map((block,index)=>({index,query:qs[index],block})).filter(x=>!present.has(norm(x.block)));
 const supplierOpens=[...new Set(jointFull.match(/^open .+$/gm))].join("\n");
 const supplierTail="\n\n"+supplierOpens+"\n\n"+missing.map(x=>x.block+"\n\n#print axioms "+x.query+"\n").join("\n");
 const prefix="import "+mod+"\n",suffix=supplierTail+"\n\n"+ownTail;
 return {public:publicAudit,full:prefix+clusterFull+suffix,prefix,suffix,supplier_tail:supplierTail,supplier_missing:missing,own_tail:ownTail};
}