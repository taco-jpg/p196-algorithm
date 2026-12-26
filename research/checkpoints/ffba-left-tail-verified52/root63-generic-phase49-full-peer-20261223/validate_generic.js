function validateGeneric(i,h){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const s=i.source;ck("source_sha",h.sha256(s)==="01c841fc6b50c5b6a17a24620e2ccfcc4d394ffa1f3392ed85a1d68e29e48895");ck("source_bytes",h.utf8(s).length===8231);
 ck("accepted607",i.core.accepted_count===607);ck("no_escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));ck("guards",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option Elab.async false"));
 const imports=[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);ck("exact_single_import",imports.length===1&&JSON.stringify(imports)===JSON.stringify(i.deps.direct_imports));
 ck("fourteen_sources",i.deps.suppliers.length===14);let accepted=0,pending=0;const adopted=[];
 for(const d of i.deps.suppliers){const t=i.support[d.module],p=i.core.pairs.find(p=>p.module===d.module);ck(d.module+":source_sha",h.sha256(t)===d.source_sha256);ck(d.module+":source_bytes",h.utf8(t).length===d.source_bytes);
 if(d.accepted_tuple){accepted++;ck(d.module+":current_source",p?.source_sha256===d.source_sha256);ck(d.module+":current_object",p?.object_sha256===d.accepted_tuple.object_sha256);ck(d.module+":current_imports",JSON.stringify(p?.imports)===JSON.stringify(d.accepted_tuple.imports));}
 else{pending++;ck(d.module+":not_accepted",!p);ck(d.module+":full_parent_peer",i.uniform_peer.source.sha256===d.source_sha256&&i.uniform_peer.native_status==="SOURCE_ONLY_NATIVE_PENDING_ROOT_OWNED");}
 adopted.push({...d,current607_tuple:p??null});}
 ck("thirteen_accepted_one_pending",accepted===13&&pending===1);ck("thirtytwo_apis",i.apis.length===32);
 for(const a of i.apis){const t=i.support[a.module];ck(a.name+":full_contract",t.includes(a.full_text));ck(a.name+":source_identity",h.sha256(t)===a.source_sha256);const d=i.deps.suppliers.find(d=>d.module===a.module);ck(a.name+":git_identity",d.source_git_blob===a.source_git_blob);}
 ck("three_proofs",[...s.matchAll(/^(?:private )?theorem /gm)].length===3);ck("two_public",[...s.matchAll(/^theorem /gm)].length===2);
 ck("three_headers",Object.keys(i.headers.headers).length===3);for(const [n,t]of Object.entries(i.headers.headers))ck(n+":exact_header",s.includes(t));
 ck("three_definitions",i.defs.length===3);for(const d of i.defs)ck(d.name+":exact_definition",s.includes(d.full_text));
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends=i.registry.endpoints.map(x=>x.split(".").at(-1));ck("two_complete_audits",JSON.stringify(audits)===JSON.stringify(ends)&&audits.length===2);
 ck("full_terminal16",s.includes("phase50Prefix D=E++[16]"));ck("actual_tail_inlet",s.includes("X=N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0"));
 ck("same_actual_reverse0",s.includes("exitCarry T.reverse 0")&&s.includes("exitCarry X.reverse 0"));ck("actual_following_reverse1",s.includes("exitCarry E.tail.reverse 1"));
 ck("nil_source_actual_outlet",s.includes("have hbad : (1:Nat)=0 := hAf"));ck("nil_aligned_actual_word",s.includes("| nil => cases hDshape"));
 ck("nil_target_actual_row",s.includes("change (0:Nat)=3 ∨ 0=7 at hcset"));ck("full_parent_return",s.includes("refine ⟨hkeep.1,hkeep.2.1,hkeep.2.2,?_⟩"));
 ck("physical_original_words",s.includes("phase49_phase50_actual_rows (Q 49) (Q 50) (Q 51) (Q 52)"));ck("uniform_no_branch_hypothesis",!s.includes("(hk2 :")&&!s.includes("(hk3 :")&&!s.includes("(hk5 :")&&!s.includes("(hk6 :"));
 ck("whole_heads_not_seconds",s.includes("FortyNineFiftyTwoRows ((Q 49).headD 0)"));
 return{summary:{total:checks.length,passed:checks.length,failed:0},checks,adopted_suppliers:adopted,audits};
}
