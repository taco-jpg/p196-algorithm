function validateK2Later(input,h) {
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const s=input.source,core=input.core,deps=input.deps.support_sources;
 ck("source_sha",h.sha256(s)==="4fb01b5cb2483f0df269033ed12b14ab724db14f9a9b4bb606cc2bff9fbe89f7");ck("source_bytes",h.utf8(s).length===7814);
 ck("accepted607",core.accepted_count===607);ck("no_escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
 ck("fixed_heartbeats",s.includes("set_option maxHeartbeats 4000000"));ck("async_false",s.includes("set_option Elab.async false"));
 const imports=[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);ck("two_exact_imports",JSON.stringify(imports)===JSON.stringify(input.deps.direct_imports));
 ck("twentytwo_suppliers",deps.length===22);let accepted=0,pending=0;const adopted=[];
 for(const d of deps){const t=input.support[d.module],p=core.pairs.find(p=>p.module===d.module);ck(d.module+":source_sha",h.sha256(t)===d.sha256);ck(d.module+":source_bytes",h.utf8(t).length===d.bytes);
 if(d.native_status==="PENDING"){pending++;ck(d.module+":pending_not_accepted",!p&&d.accepted_tuple===null);ck(d.module+":peer_pass_not_native",input.parent_peer.subject.sha256===d.sha256&&input.parent_peer.native_status==="PENDING_ROOT_ONLY_EXECUTOR_OFFLINE");}
 else{accepted++;ck(d.module+":current_source",p?.source_sha256===d.sha256);ck(d.module+":current_object",p?.object_sha256===d.accepted_tuple.object_sha256);ck(d.module+":current_imports",JSON.stringify(p?.imports)===JSON.stringify(d.accepted_tuple.imports));}
 adopted.push({...d,current607_tuple:p??null});}
 ck("twentyone_accepted_one_pending",accepted===21&&pending===1);ck("fortyeight_full_apis",input.apis.length===48);
 for(const a of input.apis){const t=input.support[a.module];ck(a.name+":exact_full_text",t.includes(a.text));ck(a.name+":api_hash",h.sha256(a.text)===a.sha256);ck(a.name+":source_identity",h.sha256(t)===a.source_sha256);}
 ck("three_new_bodies",[...s.matchAll(/^(private )?theorem /gm)].length===3);ck("two_public_bodies",[...s.matchAll(/^theorem /gm)].length===2);
 for(const a of input.headers)ck(a.name+":full_header",s.includes(a.header)&&h.sha256(a.header)===a.sha256);
 for(const a of input.defs)ck(a.name+":full_definition",s.includes(a.text)&&h.sha256(a.text)===a.sha256);
 ck("two_complete_definitions",input.defs.length===2);const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);ck("two_audits",audits.length===2);
 ck("raw46_same_c1_d0",s.includes("phase46_six_seven_complete W V (Q 47) 1 0"));
 ck("raw48_same_c1_d0",s.includes("phase48_six_seven_complete Z (Q 48) (Q 49) 1 0"));
 ck("no_physical_K6_call",!s.includes("returning_phase43_six_later_heads"));
 ck("same_U_W_preservation",s.includes("⟨L,U,W,V,h43,hFollowingSaved,hUword,h45,hW,hWne,hWf,hWr,"));
 ck("terminal14_retained",s.includes("Q 46=V++[14]"));ck("actual_tail_identified",s.includes("have hAtail : (Q 47).tail=Z"));
 return {summary:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},checks,adopted_suppliers:adopted,audits};
}
