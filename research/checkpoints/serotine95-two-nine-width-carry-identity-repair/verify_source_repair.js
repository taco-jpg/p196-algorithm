
function checkRepair(i,H,parse){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const old=parse(i.old_source),now=parse(i.source);
 add("exact original source pin",pin(i.old_source,i.old_source_pin));
 add("exact repaired source pin",pin(i.source,i.source_pin));
 add("exact paired audit pin",pin(i.audit,i.audit_pin)&&i.audit===i.old_audit);
 add("two exact proof-ending substitutions",i.frames.length===2);
 let forward=i.old_source;for(const f of i.frames){add("unique before "+f.reason,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 add("whole forward source",forward===i.source);
 let inverse=i.source;for(const f of [...i.frames].reverse()){add("unique inverse "+f.reason,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 add("whole inverse source",inverse===i.old_source);
 add("twenty-one complete declarations",old.length===21&&now.length===21);
 for(let n=0;n<old.length;n++){
  add("unchanged signature "+old[n].name,old[n].name===now[n].name&&old[n].private===now[n].private&&old[n].raw_type===now[n].raw_type);
  if(old[n].name!=="nongrowing_two_nine_affine_upper_profile")add("unchanged whole declaration "+old[n].name,old[n].text===now[n].text);
 }
 const oldPub=old.filter(x=>!x.private),pub=now.filter(x=>!x.private);
 add("both complete public declarations byte-identical",pub.length===2&&same(pub.map(x=>x.text),oldPub.map(x=>x.text)));
 add("imports options and namespace prefix exact",i.source.slice(0,i.source.indexOf("private def"))===i.old_source.slice(0,i.old_source.indexOf("private def")));
 add("existing final source axiom commands exact",i.source.slice(i.source.lastIndexOf("#print"))===i.old_source.slice(i.old_source.lastIndexOf("#print")));
 add("no unchecked escape or disabled guard",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(i.source.replace(/\/-[\s\S]*?-\//g,"").replace(/^--.*$/gm,""))&&!i.source.includes("warningAsError false"));
 for(const n of [2,3]){
  add("explicit depth"+n+" zero-carry normalization",i.source.includes("have hl"+n+"n : carry (columnSum r L) "+n+" = 0 := hl"+n));
  add("explicit depth"+n+" equality contradiction",i.source.includes("have hbad : (0 : Nat) = 1 := hl"+n+"n.symm.trans hh3\n        cases hbad"));
 }
 const full=fullAudit(i.source,i.audit,i.module,parse);
 add("complete two source/audit types unchanged",full.length===2&&full.every((x,n)=>x.raw_public_type===oldPub[n].raw_type&&x.raw_public_type===x.raw_audit_type));
 for(const f of full){
  add("eleven exact callers "+f.endpoint,f.arguments.length===11&&f.application.split(/\s+/).join(" ")===[f.endpoint,...f.arguments].join(" "));
  add("complete API raw source "+f.endpoint,i.api.raw_public_types[f.endpoint]===f.raw_public_type);
  add("complete API raw audit "+f.endpoint,i.api.raw_expanded_types[f.endpoint]===f.raw_audit_type);
 }
 add("strict native and current acceptance unclaimed",i.native_acceptance===false&&i.native_actions===0&&i.original_endpoint_requests===0&&i.source_hypotheses_removed===false);
 return {schema:"p196-two-nine-width-identity-repair-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
