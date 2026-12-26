function validateComposition(i,h){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("source_sha",h.sha256(i.source)==="182f59f21c3b7c1e1b4f88fd291c7559d2d6ca9e258410d0c65fe79875092322");ck("source_bytes",h.utf8(i.source).length===3909);
 ck("no_escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(i.source));ck("fixed_guards",i.source.includes("set_option maxHeartbeats 4000000")&&i.source.includes("set_option Elab.async false"));
 ck("three_bodies",[...i.source.matchAll(/^(?:private )?theorem /gm)].length===3);ck("two_audits",[...i.source.matchAll(/^#print axioms /gm)].length===2);
 ck("eleven_suppliers",i.suppliers.length===11);ck("twenty_apis",i.apis.length===20);let a=0,p=0;
 for(const d of i.suppliers){const t=i.support[d.module],c=i.core.pairs.find(x=>x.module===d.module);ck(d.module+":exact_source",h.sha256(t)===d.source_sha256);ck(d.module+":exact_bytes",h.utf8(t).length===d.source_bytes);
 ck(d.module+":exact_imports",JSON.stringify([...t.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(d.imports));
 if(d.accepted607_tuple){a++;ck(d.module+":source_tuple",c?.source_sha256===d.source_sha256);ck(d.module+":object_tuple",c?.object_sha256===d.accepted607_tuple.object_sha256);ck(d.module+":imports_tuple",JSON.stringify(c?.imports)===JSON.stringify(d.accepted607_tuple.imports));}
 else{p++;ck(d.module+":not_accepted",!c);}}
 ck("five_accepted_six_pending",a===5&&p===6);
 for(const c of i.apis){ck(c.name+":full_contract",i.support[c.module].includes(c.text));ck(c.name+":contract_hash",h.sha256(c.text)===c.text_sha256);ck(c.name+":source_hash",h.sha256(i.support[c.module])===c.source_sha256);}
 for(const[n,t]of Object.entries(i.headers))ck(n+":complete_header",i.source.includes(t));for(const d of i.defs)ck(d.name+":complete_definition",i.source.includes(d.text));
 ck("no_extra_head_premise",!i.headers.returning_phase43_two_uniform_filtered.includes("(h49 :"));
 ck("same_actual_coordinates",i.source.includes("htwo.2.2.2.2.2.2.2 huniform.2.2.2.2"));ck("both_complete_producers",i.source.includes("exact ⟨hopen,huniform,hports⟩"));
 ck("original_terminal_two",i.source.includes("(hrow12 : Q 12=P++[2])"));ck("original_second_nine",i.source.includes("(h9 : (Q 33).tail.headD 0=9)"));
 const byModule=Object.fromEntries(i.suppliers.map(d=>[d.module,d])),seen=new Set(),accepted=new Set(),pending=new Set();
 function visit(m){if(m==="Std"||!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const s=byModule[m],c=i.core.pairs.find(x=>x.module===m);ck("reachable:"+m,!!s||!!c);if(c)accepted.add(m);else pending.add(m);for(const d of (s?.imports||c.imports))visit(d);}
 for(const m of [...i.source.matchAll(/^import (\S+)/gm)].map(m=>m[1]))visit(m);
 ck("six_pending_reachable",pending.size===6);return{summary:{total:checks.length,passed:checks.length,failed:0},checks,reachable:{accepted:[...accepted],pending:[...pending]},native_status:"PENDING"};
}
