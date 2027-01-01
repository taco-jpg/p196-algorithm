"use strict";
return function focusedReview(I,M){
 const get=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];},obj=k=>JSON.parse(get(k));
 const Z=obj("HELPERS"),H=Function(Z.H)(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(get("PARSER"))();
 const cache=new Map(),ident=s=>{if(!cache.has(s))cache.set(s,H.ident(s));return cache.get(s);},clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],eq=(id,a,b)=>{const aa=JSON.stringify(a),bb=JSON.stringify(b),pass=aa===bb;checks.push(pass?{id,pass}:{id,pass,actual:aa&&aa.length>1800?{serialized_identity:ident(aa)}:a,expected:bb&&bb.length>1800?{serialized_identity:ident(bb)}:b});},yes=(id,x)=>eq(id,!!x,true);
 const C=obj("CONFIG"),A=obj("API"),PA=obj("PARENT_API"),own=A.declarations,used=A.used_contracts,source=get("SOURCE"),all=[...own,...used];
 const named=n=>{const xs=own.some(d=>d.name===n)?own:used,ds=xs.filter(d=>d.name===n);if(ds.length!==1)throw Error(n+": "+ds.length);return ds[0];};
 const roles=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 for(const x of M.inputs)eq("input."+x.role,ident(get(x.role)),x.identity);
 eq("selection.source",ident(source),A.source);eq("selection.api_source_pin",A.source.git_blob,C.source);eq("selection.public",ident(get("PUBLIC")),A.public);eq("selection.full",ident(get("FULL")),A.full);
 eq("inventory.own",own.length,C.own);eq("inventory.imported",used.length,C.imported);eq("inventory.total",all.length,C.total);eq("inventory.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,C.total);
 const mask=R.maskLeanPreservingLength(source),decls=[...mask.matchAll(/^(?:private\s+)?(?:def|theorem)\s+(\S+)/gm)].map(m=>m[1]);
 eq("inventory.whole_source_declarations",decls,own.map(d=>d.name));eq("inventory.private",own.filter(d=>d.header.startsWith("private ")).length,C.private);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"],canonical=d=>fields.map(f=>d[f]);
 for(const d of own){const q=E.apiDecl(source,d.name,A.source.git_blob,d.kind);q.body=clean(q.body);q.declaration=clean(q.declaration);eq("fresh.own."+d.name,canonical(q),canonical(d));eq("fresh.literal_slice."+d.name,source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const inherited=[...PA.used_contracts,...PA.declarations];
 eq("inherited.complete_inventory",inherited.length,C.imported);
 eq("inherited.all_complete_records_literal",used,inherited);
 for(const n of C.interfaces){const d=named(n),role=roles.get(d.owner);yes("interface.owner."+n,typeof role==="string");const body=get(role),q=E.apiDecl(body,d.name,d.owner,d.kind);q.body=clean(q.body);q.declaration=clean(q.declaration);eq("interface.full_contract."+n,canonical(q).slice(0,12),canonical(d).slice(0,12));yes("interface.literal_declaration."+n,body.includes(d.declaration));}
 eq("private.copies",A.copied_private.length,C.private);
 for(const d of A.copied_private){const owner=d.donor_owner,body=get(roles.get(owner)),q=E.apiDecl(body,d.name,owner);eq("private.donor."+d.name,clean(q.declaration),d.donor_declaration);eq("private.selected."+d.name,named(d.name).declaration,d.selected_declaration);eq("private.byte_exact."+d.name,d.donor_declaration,d.selected_declaration);}
 const pub=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodyCounts=bs=>{const t=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,r=bs.filter(b=>b.proof.startsWith("funext ")).length,c=bs.filter(b=>b.proof.startsWith("constructor")).length;return[t+r+c,t,r,c];};
 eq("audit.public",[pub.length,pub.reduce((s,b)=>s+b.args.length,0),bodyCounts(pub)[0]],C.public);
 eq("audit.full",[full.length,full.reduce((s,b)=>s+b.args.length,0),bodyCounts(full)[0]],C.full);eq("audit.full_body_partition",bodyCounts(full),[C.full[2],C.terminal,5,1]);
 eq("audit.parent_count",parent.length,C.parent_assertions);eq("audit.all_parent_blocks_literal",full.slice(0,parent.length).map(b=>b.block),parent.map(b=>b.block));eq("audit.query_unique",new Set(full.map(b=>b.query)).size,C.full[0]);
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 eq("audit.public_decl_count",publicOwn.length,C.public[0]);
 for(let i=0;i<publicOwn.length;i++){const d=publicOwn[i],b=pub[i],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.own_complete."+d.name,[b.query,b.binders,b.args,b.type,b.proof],[d.qualified,d.binders,d.args,type,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")]);yes("audit.own_namespace."+d.name,b.opens.includes(d.namespace));eq("audit.appended_exact."+d.name,full[C.parent_assertions+i].block,b.block);}
 const generated=Function(get("GENERATOR"))()(I);eq("generator.public",generated.public,get("PUBLIC"));eq("generator.full",generated.full,get("FULL"));
 const inv=obj("INVERSE");
 function apply(s,ops,label){for(let i=0;i<ops.length;i++){const o=ops[i];if(o.op==="append_exact")s+=o.text;else if(o.op==="replace_prefix"){yes(label+"."+i+".prefix",s.startsWith(o.before));s=o.after+s.slice(o.before.length);}else if(o.op==="remove_exact"){eq(label+"."+i+".whole",s,o.text);s="";}else if(o.op==="remove_suffix_exact"){yes(label+"."+i+".suffix",s.endsWith(o.text));s=s.slice(0,-o.text.length);}else throw Error("Unknown inverse operation "+o.op);}return s;}
 eq("inverse.source_forward",apply("",inv.source.operations,"sourceForward"),source);eq("inverse.source_reverse",apply(source,inv.source.inverse,"sourceReverse"),"");
 eq("inverse.public_forward",apply("",inv.public_audit.operations,"publicForward"),get("PUBLIC"));eq("inverse.public_reverse",apply(get("PUBLIC"),inv.public_audit.inverse,"publicReverse"),"");
 eq("inverse.full_forward",apply(get("PARENT_FULL"),inv.full_audit.operations,"fullForward"),get("FULL"));eq("inverse.full_reverse",apply(get("FULL"),inv.full_audit.inverse,"fullReverse"),get("PARENT_FULL"));
 function header(s){const text=R.maskLeanPreservingLength(s);let first=null,offset=0,late=[],imports=[];for(const line of text.split("\n")){const q=line.trim();if(q){if(/^import\s/.test(q)){imports.push(offset);if(first!==null)late.push(offset);}else if(q!=="prelude"&&first===null)first=offset;}offset+=line.length+1;}return{length:text.length,late,imports};}
 for(const role of ["SOURCE","PUBLIC","FULL"]){const s=get(role),h=header(s),option=s.indexOf("set_option autoImplicit false"),first=role==="SOURCE"?s.search(/^(?:private\s+)?(?:def|theorem)\b/m):s.search(/^example\b/m);eq("header.mask_length."+role,h.length,s.length);eq("header.no_late_imports."+role,h.late,[]);yes("header.autoImplicit_before."+role,option>=0&&first>option);}
 eq("source.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import "+PA.module]);yes("source.no_admission_or_native",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(mask));
 const main=named(C.main),pm=named(C.parent_main),data=named(C.data),pd=named(C.parent_data),local=named(C.local),record=named(C.record);
 eq("endpoint.original17",[main.binders,main.args,main.arity],[pm.binders,pm.args,C.endpoint_arity]);eq("endpoint.whole_parent_first",main.type,"("+pm.type+") ∧\n    "+C.data+" L W P J a r u v q h p g b c e f");
 eq("endpoint.all_guarded_leaf",data.body,pd.body.replaceAll(C.parent_record,C.record));eq("endpoint.parent_call_once",main.body.split("have retained := "+C.parent_main).length-1,1);eq("endpoint.local_call_once",main.body.split("exact "+C.local).length-1,1);
 eq("local.arities",[local.arity,record.arity],[C.local_arity,C.record_arity]);yes("local.whole_parent_first",record.body.startsWith(C.parent_record+" L W P J a r u v q h p g b c e f i s j ∧"));
 for(const x of C.source_checks)yes("source.fact."+x.id,named(x.declaration).declaration.includes(x.needle));
 for(const x of C.once)eq("source.once."+x.needle,named(x.declaration).body.split(x.needle).length-1,x.count);
 const room=local.body.indexOf(C.room_needle);yes("room.present",room>=0);for(const call of C.before_maps)yes("room.before."+call,local.body.indexOf(call)>room);
 yes("scope.no_R9_actual_cast",!/\bEarlierQOneActualPorts\b/.test(mask));yes("scope.no_new_transport_call",!/\bone_ten_to_existing_exit\b/.test(mask));
 const math=obj("MATH");eq("math.findings",math.findings,[]);for(const t of math.topics){const d=named(t.declaration);eq("math.owner."+t.topic,d.owner,t.owner);yes("math.exact_anchor."+t.topic,d.declaration.includes(t.needle));eq("math.status."+t.topic,t.status,"PASS_SOURCE_INSPECTION");}
 const AC=obj("AUTHOR_COMPLETE"),AR=obj("AUTHOR_RECEIPT"),RP=obj("AUTHOR_REPORT"),RR=obj("AUTHOR_REPRODUCTION");
 eq("author.complete_receipt",AR.complete,ident(get("AUTHOR_COMPLETE")));eq("author.member_count",AC.members.length,C.author_members);
 for(const m of AC.members)eq("author.member."+m.role,ident(m.body),m.identity);
 eq("author.selected_source",AC.members.find(m=>m.role==="SOURCE").body,source);eq("author.selected_api",AC.members.find(m=>m.role==="API").body,get("API"));
 eq("author.report_counts",[RP.counts.checks,RP.counts.passed,RP.counts.failed],[C.author_checks,C.author_checks,0]);eq("author.report_check_length",RP.checks.length,C.author_checks);yes("author.report_all_pass_entries",RP.checks.every(x=>x.pass===true));eq("author.report_failures",RP.failures,[]);
 eq("author.claimed_checker",RR.checker,ident(get("AUTHOR_CHECKER")));eq("author.claimed_inputs",RR.inputs,ident(get("AUTHOR_INPUTS")));eq("author.claimed_source",RR.source,A.source);eq("author.claimed_saved_report",RR.report,ident(get("AUTHOR_REPORT")));eq("author.claimed_reproduced_report",RR.reproduced_report,ident(get("AUTHOR_REPORT")));eq("author.claimed_byte_exact",RR.byte_exact,true);
 const PP=obj("PARENT_PEER_DECISION"),PR=obj("PARENT_PEER_RECEIPT");eq("parent.peer_status",PP.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("parent.peer_source",PP.selected.source,PA.source);eq("parent.peer_api",PP.selected.api,ident(get("PARENT_API")));eq("parent.peer_receipt_decision",PR.decision,ident(get("PARENT_PEER_DECISION")));eq("parent.peer_receipt_complete",PR.complete,ident(get("PARENT_PEER_COMPLETE")));
 eq("parent.pending_at_construction",obj("DEPENDENCIES").parent.independent_peer,C.pending_label);eq("execution.author_native",A.execution.native,0);
 if(I.CORE_PEER_DECISION){const cd=obj("CORE_PEER_DECISION"),cr=obj("CORE_PEER_RECEIPT"),d=named("earlier_q_one_from_before_flat");eq("core.closed_source",cd.core_source,ident(get(roles.get(d.owner))));eq("core.receipt_source",cr.core_source,cd.core_source);eq("core.receipt_decision",cr.decision,ident(get("CORE_PEER_DECISION")));eq("core.source_only_status",cd.status,"SOURCE_ONLY_UNCOMPILED");}
 const failures=checks.filter(x=>!x.pass);
 return{schema:C.label+"_FOCUSED_INDEPENDENT_REPORT_V1",status:failures.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,fresh_declarations:C.own,fresh_actual_interfaces:C.interfaces.length,inherited_full_contracts:C.imported,total_contracts:C.total,inherited_assertions:C.parent_assertions,public:C.public,full:C.full,terminal_rfl:C.terminal,math_topics:math.topics.length},checks,failures,author_evidence:{reported_checks:C.author_checks,published_report_authenticated:true,saved_reproduction_claim_authenticated:true,ancestral_checker_reexecuted:false,qualification:C.author_replay_policy},scope:C.scope,execution:{lean:0,native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
};