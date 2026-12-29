function reviewCurrent238Repair(files, original, priorAudit, originalDecls, currentDecls, delta, index, H) {
 const checks = []; const check=(name,pass)=>checks.push({name,pass:!!pass});
 for(const old of originalDecls){const cur=currentDecls.find(d=>d.name===old.name);check("original header:"+old.name,!!cur&&cur.header===old.header);if(old.name!=="same_twelve_middle_low011_support")check("unchanged other declaration:"+old.name,!!cur&&cur.block===old.block);}
 const source=files["source/OneEightLow111TwelveMiddleSuccessor.lean"], audit=files["source/OneEightLow111TwelveMiddleSuccessorAudit.lean"];
 const extras=currentDecls.filter(d=>!originalDecls.some(o=>o.name===d.name));
 check("ten new private theorem declarations",extras.length===10&&extras.every(d=>d.private&&d.kind==="theorem"));
 check("same initial imports and options",source.slice(0,source.indexOf("private theorem"))===original.slice(0,original.indexOf("private theorem")));
 check("no forbidden proof shortcut",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source)));
 check("no omega in large support body",!(/\bomega\b/.test(currentDecls.find(d=>d.name==="same_twelve_middle_low011_support").body)));
 for(const m of index.members){const p=H.fingerprint(files[m.path]);check("whole input:"+m.path,p.bytes===m.bytes&&p.sha256===m.sha256&&p.git_blob_sha1===m.git_blob_sha1);}
 let forward=original;for(const g of delta.groups){check("unique forward:"+g.id,forward.split(g.before).length-1===g.occurrences);forward=forward.replace(g.before,g.after);}check("whole forward current source",forward===source);
 let inverse=source;for(const g of [...delta.groups].reverse()){check("unique inverse:"+g.id,inverse.split(g.after).length-1===g.occurrences);inverse=inverse.replace(g.after,g.before);}check("whole inverse original source",inverse===original);
 check("exact full audit unchanged",audit===priorAudit);
 check("unchanged original four query commands",JSON.stringify(source.match(/^#(?:check|print axioms).*$/gm))===JSON.stringify(original.match(/^#(?:check|print axioms).*$/gm))&&(source.match(/^#(?:check|print axioms).*$/gm)||[]).length===4);
 for(const d of extras){check("isolated helper context:"+d.name,!(/\b(P|U|W|L|carry|nextColumns|Matched|LowerMismatch|UpperMismatch)\b/.test(d.header.replace(/middle_terminal_cut[\s\S]*/,"middle_terminal_cut"))));}
 check("exact17 groups and unchanged target declarations",delta.groups.length===17&&currentDecls.length===29&&originalDecls.length===19);
 return checks;
}
