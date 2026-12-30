function reviewFree65Overlay(load,H){
const h=load("cp181_free65_overlay_handoff"),ix=load("cp181_free65_overlay_index"),inv=load("cp181_free65_overlay_inverse"),api=load("cp181_free65_overlay_api"),oldapi=load("cp181_free65_old_api"),oldpeer=load("cp181_free65_original_peer");
const checks=[];const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});const txt=s=>load("cp181_blob_"+s)??load("cp180_blob_"+s);const pin=p=>check("full pin "+p.git_blob,same(p3(H.pin(txt(p.git_blob))),p3(p)));
for(const p of [h.current_aggregate,h.current_actual,h.complete_api,h.whole_inverse,h.author_comparison,h.blocked_original_peer.report,h.blocked_original_peer.comparison,h.parser_evidence,h.index])pin(p);
check("two exact sources",inv.files.length===2);let total=0;
for(const f of inv.files){
const a=txt(f.prior.git_blob),b=txt(f.current.git_blob);pin(f.prior);pin(f.current);
check("recorded whole original "+f.kind,f.prior_full_text===a);check("recorded whole successor "+f.kind,f.current_full_text===b);
check("whole identifier-only inverse "+f.kind,b.replaceAll("«at»","at")===a);
const lines=a.split("\n");for(const op of f.operations){check("exact old line "+f.kind+":"+op.line,lines[op.line-1]===op.before);check("exact quoted-only line "+f.kind+":"+op.line,op.after.replaceAll("«at»","at")===op.before);lines[op.line-1]=op.after;total++;}
check("whole forward reconstruction "+f.kind,lines.join("\n")===b);
check("exact per-source escape count "+f.kind,(b.match(/«at»/g)??[]).length===(f.kind==="aggregate"?3:11));
check("all imports unchanged "+f.kind,same(a.match(/^import .+$/gm),b.match(/^import .+$/gm)));
check("all limits unchanged "+f.kind,same(a.match(/^set_option .+$/gm),b.match(/^set_option .+$/gm)));
check("all print commands unchanged "+f.kind,same(a.match(/^#print axioms .+$/gm),b.match(/^#print axioms .+$/gm)));
check("no forbidden proof escape "+f.kind,!/\b(sorry|admit|native_decide|unsafe)\b/.test(b)&&!/^\s*axiom\s/m.test(b));
}
check("exact14 edits",total===14&&inv.edit_count===14);
const actual=txt(h.current_actual.git_blob),oldActual=txt(inv.files.find(x=>x.kind==="actual").prior.git_blob);
check("both tactic locations unchanged",same(actual.match(/\bat (target|hThree)\b/g),oldActual.match(/\bat (target|hThree)\b/g))&&(actual.match(/\bat (target|hThree)\b/g)??[]).length===2);
check("exact escaped declaration",txt(h.current_aggregate.git_blob).includes("def «at» (s : Nat) : List (List Nat) :="));
check("same declared kernel name",inv.kernel_name_unchanged==="W20ScalarT240.Terminal22Selected16Free65.at");
check("old692 checks retained",oldpeer.counts.independent_static_checks===692&&oldpeer.counts.failed_integrity_or_scope_checks===0&&oldpeer.status==="BLOCKED_SOURCE_DERIVED_RESERVED_IDENTIFIER");
check("complete API count",api.own.length===9&&api.called.length===49&&api.source_map.length===26);
const oldRecords=new Map([...oldapi.own,...oldapi.called].map(x=>[x.qualified_name,x]));
for(const r of [...api.own,...api.called]){
const old=oldRecords.get(r.qualified_name);check("same public name "+r.qualified_name,!!old&&r.kind===old.kind&&r.private===old.private);
for(const part of ["full","type","separator","body"])check("same semantic "+part+" "+r.qualified_name,r[part].replaceAll("«at»","at")===old[part]);
for(const [part,k]of [["full","full_pin"],["type","type_pin"],["body","body_pin"]])check("new "+part+" hash "+r.qualified_name,same(p3(H.pin(r[part])),p3(r[k])));
check("complete declaration parts "+r.qualified_name,r.full===r.type+r.separator+r.body);
if(r.source.git_blob===h.current_actual.git_blob||r.source.git_blob===h.current_aggregate.git_blob){const s=txt(r.source.git_blob),start=s.indexOf(r.full);check("exact new source interval "+r.qualified_name,start>=0&&H.utf8(s.slice(0,start)).length===r.start_byte&&H.utf8(s.slice(0,start+r.full.length)).length===r.end_byte);}
else check("all other sources identical "+r.qualified_name,same(p3(r.source),p3(old.source)));
}
check("75 unique file paths",ix.files.length===75&&new Set(ix.files.map(x=>x.path)).size===75);
for(const f of ix.files)check("valid durable pin "+f.path,/^[0-9a-f]{40}$/.test(f.git_blob)&&Number.isSafeInteger(f.bytes)&&/^[0-9a-f]{64}$/.test(f.sha256));
return {schema:"p196-free65-at-overlay-root-review-v1",status:"CLOSED_SOURCE_MATH_API_NATIVE_PENDING",check_count:checks.length,checks,original_peer:h.blocked_original_peer,current_aggregate:h.current_aggregate,current_actual:h.current_actual,complete_api:h.complete_api,whole_inverse:h.whole_inverse,index:h.index,parser_evidence:h.parser_evidence,meaning:"Only reserved identifier spelling changes. All original conditional mathematical types and proofs are identical modulo same-name escaping. Existing692-check mathematical review is reused; no finite certificate, actual entry or native result is inferred.",host_invocations:0,native_invocations:0,finite_evaluations:0,extractions:0};
}
