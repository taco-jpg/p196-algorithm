function reviewPublicExpansion(input) {
 const delta=JSON.parse(input.delta),checks=[],add=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 let text=input.before;const patches=[];
 for(let i=0;i<delta.patches.length;i++){const p=delta.patches[i],at=text.indexOf(p.before);add("unique public-header patch "+i,at>=0&&text.indexOf(p.before,at+p.before.length)<0&&p.before.endsWith(":= by")&&p.after.endsWith(":= by"));patches.push({...p,offset:at});text=text.slice(0,at)+p.after+text.slice(at+p.before.length);}
 add("whole public-header forward equality",text===input.after);
 for(let i=patches.length-1;i>=0;i--){const p=patches[i];add("inverse public-header bytes "+i,text.slice(p.offset,p.offset+p.after.length)===p.after);text=text.slice(0,p.offset)+p.before+text.slice(p.offset+p.after.length);}
 add("whole public-header inverse equality",text===input.before);
 add("whole imported audit preserved",input.oldAudit===input.newAudit);
 const spans=s=>{const ms=[...s.matchAll(/^(?:(?:private )?(?:theorem|def)) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:s.indexOf("\n#print axioms",m.index);if(end<0)end=s.length;return[m[1],s.slice(m.index,end).replace(/\s*\/--[\s\S]*$/,"").trimEnd()];}));};
 const a=spans(input.before),b=spans(input.after),pub=[...input.after.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)],oldPub=[...input.before.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)],aud=[...input.newAudit.matchAll(/^example ([\s\S]*?) := by/gm)],publicNames=new Set(pub.map(m=>m[1])),types={};
 add("complete declaration inventory unchanged",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
 for(const n of Object.keys(a).filter(n=>!publicNames.has(n)))add("complete private/definition "+n,a[n]===b[n]);
 add("ordered public names unchanged",JSON.stringify(pub.map(x=>x[1]))===JSON.stringify(oldPub.map(x=>x[1])));
 add("public/audit cardinality",pub.length===aud.length&&pub.length===input.endpoints.length);
 for(let i=0;i<pub.length;i++){
  const n=pub[i][1];add("complete public proof "+n,a[n].slice(a[n].indexOf(":= by"))===b[n].slice(b[n].indexOf(":= by")));
  const raw=pub[i][2].trim(),audit=aud[i][1].trim();add("strict raw public/audit bytes "+n,raw===audit);types[input.endpoints[i]]=raw;
 }
 const command=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);add("source FQN commands unchanged",JSON.stringify(command(input.after))===JSON.stringify(command(input.before))&&JSON.stringify(command(input.after))===JSON.stringify(input.endpoints));
 add("audit FQN commands exact",JSON.stringify(command(input.newAudit))===JSON.stringify(input.endpoints));
 return{checks_passed:checks.length,checks_failed:0,checks,patches,full_public_types:types,full_expanded_types:types,full_expanded_audit_matches_public_type_byte_for_byte:true,native_executions:0};
}
