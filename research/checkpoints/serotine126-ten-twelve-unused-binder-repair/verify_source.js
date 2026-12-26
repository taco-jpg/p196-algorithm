return function verify(input, pin) {
 const checks=[];const check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const baseline=input.baseline,source=input.source,audit=input.audit,oldAudit=input.baselineAudit,peer=input.peer,edits=input.edits;
 check("selected baseline equals genuine reviewed source",JSON.stringify(pin(baseline))===JSON.stringify({bytes:peer.source.bytes,sha256:peer.source.sha256,git_blob_sha1:peer.source.git_blob_sha1}));
 check("baseline audit equals genuine reviewed audit",JSON.stringify(pin(oldAudit))===JSON.stringify({bytes:peer.audit.bytes,sha256:peer.audit.sha256,git_blob_sha1:peer.audit.git_blob_sha1}));
 check("full audit unchanged",audit===oldAudit);
 check("exact three-byte increase",pin(source).bytes===pin(baseline).bytes+3);
 check("exact three substitutions",edits.length===3);
 let forward=baseline;
 for(const [i,e] of edits.entries()){check("patch "+(i+1)+" before bytes",forward.slice(e.offset,e.offset+e.before.length)===e.before);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
 check("whole-source forward equality",forward===source);
 let inverse=source;
 for(const [i,e] of [...edits].reverse().entries()){check("inverse "+(i+1)+" after bytes",inverse.slice(e.offset,e.offset+e.after.length)===e.after);inverse=inverse.slice(0,e.offset)+e.before+inverse.slice(e.offset+e.after.length);}
 check("whole-source inverse equality",inverse===baseline);
 function declarations(s){const m=[...s.matchAll(/^(private )?(?:noncomputable )?(def|theorem|abbrev)\s+([A-Za-z0-9_']+)/gm)];return m.map((x,i)=>{const text=s.slice(x.index,i+1<m.length?m[i+1].index:s.length),assignment=text.indexOf(":=");return {name:x[3],kind:x[2],private:!!x[1],text,header:text.slice(0,assignment),body:text.slice(assignment),rawType:text.slice(x[0].length,assignment)};});}
 const oldDecl=declarations(baseline),newDecl=declarations(source);
 check("all 79 declarations retained",oldDecl.length===79&&newDecl.length===79);
 check("declaration names/order/visibility unchanged",JSON.stringify(oldDecl.map(d=>[d.name,d.kind,d.private]))===JSON.stringify(newDecl.map(d=>[d.name,d.kind,d.private])));
 const changed=[];
 for(let i=0;i<oldDecl.length;i++){const a=oldDecl[i],b=newDecl[i];check("proof or definition body unchanged: "+a.name,a.body===b.body);if(a.text!==b.text)changed.push(a.name);}
 check("only two private headers changed",JSON.stringify(changed)===JSON.stringify(["growing_three_second_scalar","growing_three_third_bone_scalar"]));
 for(const name of changed){const old=oldDecl.find(d=>d.name===name),now=newDecl.find(d=>d.name===name);let expected=old.header;for(const e of edits.filter(e=>e.declaration===name))expected=expected.replace(e.before,e.after);check("exact binder-header repair: "+name,expected===now.header);const renamed=edits.filter(e=>e.declaration===name).map(e=>e.before.match(/^\((\w+)/)[1]);check("renamed hypotheses are not named in proof body: "+name,renamed.every(n=>!new RegExp("\\b"+n+"\\b").test(old.body)));}
 const module="P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile";
 const publics=newDecl.filter(d=>!d.private&&d.kind==="theorem");
 check("exact four public endpoints",publics.length===4&&JSON.stringify(publics.map(d=>module+"."+d.name))===JSON.stringify(peer.endpoints));
 const examples=[...audit.matchAll(/^example\b/gm)].map((m,i,all)=>{const text=audit.slice(m.index,i+1<all.length?all[i+1].index:audit.length);return text.slice(m[0].length,text.indexOf(":="));});
 check("exact four full audit examples",examples.length===4);
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},rawEquality={};
 for(let i=0;i<publics.length;i++){const d=publics[i],fqn=module+"."+d.name,old=oldDecl.find(x=>x.name===d.name);
  rawPublic[fqn]=d.rawType;rawExpanded[fqn]=examples[i];fullPublic[fqn]=d.rawType.trim();fullExpanded[fqn]=examples[i].trim();rawEquality[fqn]=d.rawType===examples[i];
  check("whole public declaration unchanged: "+d.name,old.text===d.text);
  check("full public type equals genuine baseline: "+d.name,fullPublic[fqn]===peer.full_public_types[fqn]);
  check("full expanded audit equals genuine baseline: "+d.name,fullExpanded[fqn]===peer.full_expanded_types[fqn]);
  check("full public/audit trim equality: "+d.name,fullPublic[fqn]===fullExpanded[fqn]);
 }
 check("imports byte-identical",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(baseline.match(/^import .+$/gm)));
 check("options byte-identical",JSON.stringify(source.match(/^set_option .+$/gm))===JSON.stringify(baseline.match(/^set_option .+$/gm)));
 check("source axiom commands unchanged",JSON.stringify(source.match(/^#print axioms .+$/gm))===JSON.stringify(baseline.match(/^#print axioms .+$/gm)));
 check("no new placeholder or nonstandard proof command",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source.replace(/\/--[\s\S]*?-\//g,"")));
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,changed_private_headers:changed,all_proof_bodies_preserved:oldDecl.every((x,i)=>x.body===newDecl[i].body),raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_equality:rawEquality};
};