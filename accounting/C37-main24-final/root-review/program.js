return function review(H,C,I){
const checks=[],ck=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Object.assign(Error(id),{checks});},eq=(a,b)=>C(a)===C(b),pin=x=>({bytes:x.bytes,git_blob:x.git_blob,sha256:x.sha256}),typed=x=>x?{...pin(x),mode:x.mode}:null;
const rec=Object.fromEntries(I.source.records.map(r=>[r.role,r]));const doc=k=>JSON.parse(rec[k].complete_utf8);
for(const r of I.source.records)ck("whole-inline:"+r.role,eq(H.pin(r.complete_utf8),r.identity));
const pairCheck=(p,label)=>{for(const side of ["before","after"])ck(label+":"+side+":whole",eq(H.pin(p[side].complete_utf8),p[side].identity));
for(const dir of ["forward","inverse"]){let current=p[dir==="forward"?"before":"after"].complete_utf8;const expected=p[dir==="forward"?"after":"before"].complete_utf8;
if(p[dir].every(h=>Number.isInteger(h.offset_utf16))){for(const [i,h]of p[dir].entries()){ck(label+":"+dir+":"+i+":preimage",current.slice(h.offset_utf16,h.offset_utf16+h.before.length)===h.before);current=current.slice(0,h.offset_utf16)+h.after+current.slice(h.offset_utf16+h.before.length);}ck(label+":"+dir+":whole",current===expected);}
else{let bytes=H.utf8(current);for(const [i,h]of p[dir].entries()){const before=H.utf8(h.before),after=H.utf8(h.after),n=h.offset_utf8;ck(label+":"+dir+":"+i+":preimage",Number.isInteger(n)&&n>=0&&n+before.length<=bytes.length&&before.every((b,j)=>bytes[n+j]===b));const next=new Uint8Array(bytes.length-before.length+after.length);next.set(bytes.slice(0,n));next.set(after,n);next.set(bytes.slice(n+before.length),n+after.length);bytes=next;}const target=H.utf8(expected);ck(label+":"+dir+":whole",bytes.length===target.length&&bytes.every((b,j)=>b===target[j]));}}};
for(const p of I.original.pairs)pairCheck(p,"original:"+p.role);for(const p of I.binding.pairs)pairCheck(p,"actual-binding:"+p.role);
const component=doc("c37:component-hosted"),rows=component.components[0].entries,overlay=doc("main24:source-overlay"),opmap=new Map(overlay.operations.map(o=>[o.path,o]));
ck("exact-row-domain",rows.length===153&&opmap.size===153&&new Set(rows.map(r=>r.path)).size===153);ck("slot37",component.slot===37);
for(const r of rows){const o=opmap.get(r.path);ck("typed-leaf:"+r.path,!!o&&eq(typed(r.before),typed(o.before))&&eq(typed(r.after),typed(o.after)));ck("explicit-edit-domain:"+r.path,Array.isArray(r.source_to_current));
if(r.origin){ck("origin:"+r.path,!!o.origin&&r.origin.commit===o.origin.commit&&r.origin.tree===o.origin.tree&&r.origin.path===o.origin.path&&eq(typed(r.origin.identity),typed(o.origin)));if(r.immutable)ck("immutable:"+r.path,r.policy==="historical"&&eq(r.origin.identity,r.after)&&r.source_to_current.length===0);}
else ck("authored:"+r.path,o.origin==null);
if(r.preserved_original_path){const saved=rows.find(x=>x.path===r.preserved_original_path);ck("one-hop:"+r.path,!!saved&&saved.immutable&&eq(typed(saved.after),typed(r.origin.identity)));}}
for(const x of I.byteproof.complete_source_pairs){const row=rows.find(r=>r.path===x.path);ck("byte-hunks:"+x.path,!!row&&eq(row.source_to_current,x.forward_UTF8_hunks));pairCheck({before:x.complete_before,after:x.complete_after,forward:x.forward_UTF8_hunks.map(h=>({offset_utf8:h.offset,before:h.old,after:h.new})),inverse:x.inverse_UTF8_hunks.map(h=>({offset_utf8:h.offset,before:h.old,after:h.new}))},"physical-source:"+x.path);}
const getPair=role=>I.binding.pairs.find(p=>p.role===role),pp=getPair("C37-actual-bound-plan"),dp=getPair("C37-actual-bound-DATA"),oldP=JSON.parse(pp.before.complete_utf8),oldD=JSON.parse(dp.before.complete_utf8),P=doc("c37:bound:plan"),D=doc("c37:bound:DATA"),F=doc("c37:bound:fit"),A=doc("main24:Root-adoption"),B=P.current_main24_actual_binding;
ck("plan-after-selected",pp.after.complete_utf8===rec["c37:bound:plan"].complete_utf8);ck("DATA-after-selected",dp.after.complete_utf8===rec["c37:bound:DATA"].complete_utf8);
for(const k of Object.keys(oldP))if(!["status","candidate","current_main24_append"].includes(k))ck("unchanged-plan:"+k,eq(P[k],oldP[k]));
for(const k of Object.keys(oldD))if(!["status","candidate","source_plan","worker_source_manifest","request_template","main24_accounting_append"].includes(k))ck("unchanged-DATA:"+k,eq(D[k],oldD[k]));
for(const k of Object.keys(oldD.request_template))if(!["candidate","plan","inputs"].includes(k))ck("unchanged-request:"+k,eq(D.request_template[k],oldD.request_template[k]));
ck("34-parts-35-components",P.parts.length===34&&F.current.components===35&&P.parts.at(-1).git_blob===rec["c37:component-hosted"].identity.git_blob);
ck("153-operations-150-new",rows.filter(r=>r.before===null).length===150&&P.counts.change_records===18589&&P.counts.candidate_files===37112);
const oldAlias=pp.before.identity.git_blob,newAlias=pp.after.identity.git_blob,inputs=D.request_template.inputs;
ck("old-plan-removed",oldD.request_template.inputs[oldAlias]?.identity.git_blob===oldAlias&&!Object.hasOwn(inputs,oldAlias));ck("new-plan-identity",eq(inputs[newAlias].identity,pp.after.identity));
for(const [k,v]of Object.entries(oldD.request_template.inputs))if(k!==oldAlias)ck("nonplan-alias:"+k,eq(inputs[k],v));
const aliases=Object.values(inputs),sum=aliases.reduce((n,v)=>n+v.identity.bytes,0),max=Math.max(...aliases.map(v=>v.identity.bytes));
ck("exact-input-measure",aliases.length===136&&sum===142726777&&max===31124752&&sum===F.current.declared_input_bytes&&max===F.current.maximum_declared_input_bytes);
ck("fixed-adopted-candidate",eq(P.candidate,{commit:"f2c84c7e86cbd0728b90bcd6779c2b72dbe4bb07",tree:"75cf72d0f49b186b83fac853d04746a495f261fe"})&&eq(P.candidate,D.candidate)&&eq(D.candidate,D.request_template.candidate)&&eq(A.actual,B.actual_physical_candidate));
ck("physical-adoption",A.status==="ADOPTED_PHYSICAL_SUBJECT_MIGRATION_FINAL_GATES_PENDING"&&eq(A.actual,doc("main24:peer-actual").actual));
ck("physical-source-reuse",eq(A.independent_SOURCE,rec["main24:peer-source"].identity)&&eq(A.independent_ACTUAL,rec["main24:peer-actual"].identity)&&eq(B.Root_physical_adoption,rec["main24:Root-adoption"].identity));
const peer=doc("c38:accepted-worker-peer");
ck("accepted-worker",eq(B.accepted_worker_packet,peer.accepted_final_worker.worker_packet)&&eq(B.accepted_worker_manifest,peer.accepted_final_worker.worker_manifest)&&eq(D.worker_source_manifest,B.accepted_worker_manifest)&&D.worker_source_manifest.git_blob==="793bcb9b8779703dee9a007992279f6a1476b7fb");
const contexts=[...new Set([...F.context_derivation.preserved_known_contexts,P.candidate.commit])].sort();ck("exact-context-union",contexts.length===34&&eq(contexts,F.context_derivation.exact_known_context_union)&&eq(contexts,B.exact_context_union));
ck("explicit-source-no-fallback",rows.every(r=>Array.isArray(r.source_to_current)));ck("selected-preimages-not-recounted",F.current.implicit_original_tuples===222&&F.current.selected_preimage_limit===512);
for(const k of ["source_manifest","source_review","input_review","execution_authority"])ck("unbound-request:"+k,D.request_template[k]===null);
for(const k of ["final_context_fit","native31","docs32","final_candidate","final_INPUT","authority","runtime"])ck("unbound-final:"+k,B[k]===null);
ck("forward-count",I.binding.pairs.reduce((n,p)=>n+p.forward.length,0)===29);ck("inverse-count",I.binding.pairs.reduce((n,p)=>n+p.inverse.length,0)===29);
return {status:"PASS_FIXED_C37_SOURCE_AND_ACTUAL_BINDING",checks,count:checks.length,failures:checks.filter(c=>!c.pass).length,summary:{rows:153,parts:34,components:35,aliases:136,declared_input_bytes:sum,maximum_input_bytes:max,known_contexts:contexts.length,implicit_preimages_reused:222,original_pairs:I.original.pairs.length,binding_pairs:I.binding.pairs.length,physical_source_pairs:I.byteproof.complete_source_pairs.length,Python_executed:false,physical_mutations:0,final_fit:false}};
};