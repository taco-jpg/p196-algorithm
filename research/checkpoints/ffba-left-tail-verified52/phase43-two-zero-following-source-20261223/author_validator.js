function validateZero(i,h){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("source",h.sha256(i.source)==="fb88b67963f6f5f97368999889d4bb6ded5d071e117b85c447a41a2de5ab5474"&&h.utf8(i.source).length===8124);
 ck("guards",i.source.includes("set_option maxHeartbeats 4000000")&&i.source.includes("set_option Elab.async false"));ck("no_escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(i.source));
 ck("bodies",[...i.source.matchAll(/^(?:private )?theorem /gm)].length===5);ck("audits",[...i.source.matchAll(/^#print axioms /gm)].length===4);
 ck("suppliers",i.suppliers.length===17);ck("apis",i.apis.length===20);let a=0,p=0;
 for(const d of i.suppliers){const t=i.support[d.module],c=i.core.pairs.find(x=>x.module===d.module);
 ck(d.module+":source",h.sha256(t)===d.source_sha256);ck(d.module+":bytes",h.utf8(t).length===d.source_bytes);ck(d.module+":imports",JSON.stringify([...t.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(d.imports));
 if(d.accepted607_tuple){a++;ck(d.module+":accepted",c?.source_sha256===d.source_sha256&&c?.object_sha256===d.accepted607_tuple.object_sha256&&JSON.stringify(c?.imports)===JSON.stringify(d.accepted607_tuple.imports));}else{p++;ck(d.module+":pending",!c);}}
 ck("authority_counts",a===9&&p===8);
 for(const a of i.apis){ck(a.name+":contract",i.support[a.module].includes(a.text));ck(a.name+":hashes",h.sha256(i.support[a.module])===a.source_sha256&&h.sha256(a.text)===a.text_sha256);}
 for(const[n,t]of Object.entries(i.headers))ck(n+":header",i.source.includes(t));for(const d of i.defs)ck(d.name+":definition",i.source.includes(d.text));
 ck("macro",i.source.includes(i.private_api.text));ck("target",i.private_api.target.full_body_included&&i.support[i.private_api.target.module].includes(i.private_api.target.text));
 ck("reversal_reused",!i.source.includes("List.reverse_zipWith"));ck("terminal4",i.source.includes("ShiftedNinePrefix.word D.reverse (2+exitCarry D 1)=(R++[4]).reverse"));ck("inlet0",i.source.includes("have hR0 : exitCarry R.reverse 0=1"));
 ck("no_added_nil_premise",!i.headers.phase42_nine_zero_following.includes("≠[]"));ck("full_early",i.source.includes("exact ⟨hsave,hraw.2.2⟩"));ck("full_parent",i.source.includes("exact ⟨hprior,hsum,hW,hheads⟩"));
 ck("original_terminal2",i.source.includes("(hrow12 : Q 12=P++[2])"));ck("original_second9",i.source.includes("(h9 : (Q 33).tail.headD 0=9)"));
 const map=Object.fromEntries(i.suppliers.map(d=>[d.module,d])),seen=new Set(),accepted=new Set(),pending=new Set();
 function visit(m){if(m==="Std"||!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const s=map[m],c=i.core.pairs.find(x=>x.module===m);ck("reachable:"+m,!!s||!!c);if(c)accepted.add(m);else pending.add(m);for(const d of(s?.imports||c.imports))visit(d);}
 for(const m of [...i.source.matchAll(/^import (\S+)/gm)].map(x=>x[1]))visit(m);ck("pending_count",pending.size===8);
 return{summary:{total:checks.length,passed:checks.length,failed:0},checks,reachable:{accepted:[...accepted],pending:[...pending]},native_status:"PENDING"};
}
