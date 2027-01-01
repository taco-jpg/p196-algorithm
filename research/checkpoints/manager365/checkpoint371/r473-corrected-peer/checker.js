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
 for(const d of A.copied_private){const owner=d.donor_owner.git_blob,body=get(roles.get(owner)),q=E.apiDecl(body,d.name,owner);eq("private.donor_identity."+d.name,ident(body),d.donor_owner);eq("private.donor."+d.name,clean(q.declaration),d.donor_declaration);eq("private.selected."+d.name,named(d.name).declaration,d.selected_declaration);eq("private.byte_exact."+d.name,d.donor_declaration,d.selected_declaration);}
 const pub=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodyCounts=bs=>{const t=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,r=bs.filter(b=>b.proof.startsWith("funext ")).length,c=bs.filter(b=>b.proof.startsWith("constructor")).length;return[t+r+c,t,r,c];};
 eq("audit.public",[pub.length,pub.reduce((s,b)=>s+b.args.length,0),bodyCounts(pub)[0]],C.public);
 eq("audit.full",[full.length,full.reduce((s,b)=>s+b.args.length,0),bodyCounts(full)[0]],C.full);eq("audit.full_body_partition",bodyCounts(full),[C.full[2],C.terminal,5,1]);
 eq("audit.parent_count",parent.length,C.parent_assertions);eq("audit.all_parent_blocks_literal",full.slice(0,parent.length).map(b=>b.block),parent.map(b=>b.block));eq("audit.query_unique",new Set(full.map(b=>b.query)).size,C.full[0]);
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 eq("audit.public_decl_count",publicOwn.length,C.public[0]);
 for(let i=0;i<publicOwn.length;i++){const d=publicOwn[i],b=pub[i],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.own_complete."+d.name,[b.query,b.binders,b.args,b.type,b.proof],[d.qualified,d.binders,d.args,type,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")]);yes("audit.own_namespace."+d.name,b.opens.includes(d.namespace));eq("audit.appended_exact."+d.name,full[C.parent_assertions+i].block,b.block);}
 const generated=Function(get("GENERATOR"))()(I);eq("generator.public",generated.public,get("PUBLIC"));eq("generator.full",generated.full,get("FULL"));
 const inv=obj("INVERSE"),OA=obj("OLD_API");
 function textOps(s,ops,label){for(let i=0;i<ops.length;i++){const o=ops[i];eq(label+"."+i+".unique",s.split(o.before).length-1,1);s=s.replace(o.before,o.after);}return s;}
 for(const [role,x] of [["SOURCE",inv.source],["PUBLIC",inv.audits.PUBLIC],["FULL",inv.audits.FULL]]){eq("inverse."+role+".base",ident(get("OLD_"+role)),x.base);eq("inverse."+role+".selected",ident(get(role)),x.selected);eq("inverse."+role+".forward",textOps(get("OLD_"+role),x.operations,role+".forward"),get(role));eq("inverse."+role+".reverse",textOps(get(role),x.inverse,role+".reverse"),get("OLD_"+role));}
 function objectOps(o,ops,label){o=JSON.parse(JSON.stringify(o));for(let i=0;i<ops.length;i++){const x=ops[i];let n=o;for(const k of x.path.slice(0,-1))n=n[k];const key=x.path.at(-1);eq(label+"."+i+".before",n[key],x.before);n[key]=x.after;}return o;}
 eq("inverse.API.base",ident(get("OLD_API")),inv.API.base);eq("inverse.API.selected",ident(get("API")),inv.API.selected);eq("inverse.API.forward",objectOps(OA,inv.API.operations,"API.forward"),A);eq("inverse.API.reverse",objectOps(A,inv.API.inverse,"API.reverse"),OA);

 eq("adaptation.classification",inv.classification,"SUBSTANTIVE_PARENT_CONTRACT_ADAPTATION_WITH_EXPLICIT_A12_RETENTION");
 eq("adaptation.all_ten_headers",own.map(d=>d.header),OA.declarations.map(d=>d.header));
 eq("adaptation.changed_declarations",own.filter((d,i)=>d.declaration!==OA.declarations[i].declaration).map(d=>d.name),C.changed_declarations);
 eq("adaptation.first392_ancestry_literal",used.slice(0,392),OA.used_contracts.slice(0,392));
 const oldPub=P.blocks(get("OLD_PUBLIC")),oldFull=P.blocks(get("OLD_FULL"));
 eq("adaptation.public_changed_indices",oldPub.map((x,i)=>x.block===pub[i].block?null:i).filter(x=>x!==null),[0]);
 eq("adaptation.full_changed_indices",oldFull.map((x,i)=>x.block===full[i].block?null:i).filter(x=>x!==null),[635,639]);
 eq("adaptation.all_queries_literal",full.map(b=>b.query),oldFull.map(b=>b.query));
 eq("adaptation.all_binders_arguments_literal",full.map(b=>[b.binders,b.args]),oldFull.map(b=>[b.binders,b.args]));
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

 const math=obj("MATH");eq("math.source",math.source,A.source);eq("math.parent",math.corrected_parent,PA.source);eq("math.topic_count",math.topics.length,30);
 for(const t of math.topics){const d=named(t.anchor.declaration);eq("math.owner."+t.topic,t.anchor.owner,A.source.git_blob);yes("math.exact_anchor."+t.topic,d.declaration.includes(t.needle));}
 function trimOuter(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let depth=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,t){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(depth===0&&s.startsWith(t,i)){out.push(s.slice(start,i).trim());start=i+t.length;i+=t.length-1;}}out.push(s.slice(start).trim());return out;}
 const norm=s=>s.replace(/\s+/g," ").trim(),F=obj("EXPECTED_FIELDS"),lp=splitTop(record.body,"∧"),guard=splitTop(trimOuter(lp[1]),"→"),leafFields=splitTop(trimOuter(guard[1]),"∧"),exception=splitTop(trimOuter(leafFields[4]),"→");
 eq("leaf.parent_and_guard_count",lp.length,2);eq("leaf.guard",guard[0],"q (s - 8) = 1");eq("leaf.new_fields",leafFields.length,5);
 eq("leaf.complete_physical_cells",leafFields[0],"H4CellsAt W P q h p g u v (s - 9)");
 const alternatives=splitTop(trimOuter(leafFields[1]),"∨"),survivors=splitTop(trimOuter(leafFields[3]),"∨");
 eq("leaf.preliminary_mode_count",alternatives.length,4);eq("leaf.surviving_mode_count",survivors.length,2);
 eq("leaf.final_Q3_full",norm(survivors[0]),norm(alternatives[0]));eq("leaf.final_Q8_full",norm(survivors[1]),norm(alternatives[1]));
 eq("leaf.excludes_only_Q12",leafFields[2],"q (s - 9) ≠ 12");
 eq("leaf.exceptional_guard",exception[0],"a (s - 9) = 12");
 eq("leaf.exceptional40",splitTop(trimOuter(exception[1]),"∧").map(norm),F.high_fields.map(norm));
 yes("leaf.preliminary_Q9_alias",alternatives[2].includes("q (s - 10) = 9")&&alternatives[2].includes("carry q (s - 10) = 0")&&alternatives[2].includes("carry q (W - (s - 10)) = 1"));
 yes("leaf.preliminary_Q12_H4_alias",alternatives[3].includes("q (s - 9) = 12")&&alternatives[3].includes("H4NineAt W P q h p g u v (s - 9) 3 4 9 0 0 0 1"));
 const S=obj("SUPPLY"),G=obj("ARGUMENT"),D=obj("DEPENDENCIES"),HIST=obj("HISTORY"),CONS=obj("CONSUMERS");
 eq("supply.original17",[S.original17.header,S.original17.binders,S.original17.type,S.original17.body,S.original17.arity],[main.header,main.binders,main.type,main.body,17]);
 eq("supply.pointwise",[S.pointwise.header,S.pointwise.binders,S.pointwise.type],[local.header,local.binders,local.type]);
 eq("supply.predicate",[S.predicate.header,S.predicate.body],[record.header,record.body]);
 eq("supply.quantified",[S.quantified_endpoint.header,S.quantified_endpoint.body],[data.header,data.body]);
 eq("supply.full_high40",norm(S.ancestry_branches.exceptional_fields),norm(F.high_fields.join(" ∧ ")));
 eq("supply.high_count",S.ancestry_branches.exceptional_count,40);
 eq("argument.high40",G.exceptional_fields,S.ancestry_branches.exceptional_fields);
 eq("supply.parent_selected",S.parent.source,PA.source);
 eq("supply.full48_contracts",S.direct_contracts.map(d=>canonical(d)),C.interfaces.map(n=>canonical(named(n))));
 eq("supply.current_band_projection",S.before_supplier.projection,"previousBand.1.1 : NineBandAt P g (s - 9)");
 eq("scope.no_new_caller_premise",S.scope.new_original17_caller_premise,false);eq("scope.no_new_transport",S.scope.new_transport,false);eq("scope.full_actual_UV",S.scope.full_actual_UV,true);
 const parentPeer=obj("PARENT_PEER_DECISION"),parentReceipt=obj("PARENT_PEER_RECEIPT");
 eq("dependency.closed_corrected_parent",parentPeer.selected.source,PA.source);eq("dependency.closed_corrected_API",parentPeer.selected.API,ident(get("PARENT_API")));
 eq("dependency.parent_peer_status",parentPeer.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("dependency.parent_peer_receipt",parentReceipt.decision,ident(get("PARENT_PEER_DECISION")));
 eq("dependency.pending_at_construction",D.parent.independent_status,"PENDING_AT_CONSTRUCTION");
 eq("dependency.original_rejection_retained",parentPeer.original_rejected.source.git_blob,"a3f0130e00e3d0aeffdbcf3ad8490f9722b398ec");
 const AC=obj("AUTHOR_COMPLETE"),AR=obj("AUTHOR_RECEIPT"),AReport=obj("AUTHOR_REPORT"),ARepro=obj("AUTHOR_REPRODUCTION");
 eq("custody.author_complete_receipt",ident(get("AUTHOR_COMPLETE")),AR.complete);eq("custody.author_member_count",AC.members.length,C.author_members);
 for(const m of AC.members){eq("custody.member."+m.role,ident(m.body),m.identity);const rr=AR.members.find(x=>x.role===m.role);yes("custody.receipt_member."+m.role,!!rr&&JSON.stringify(rr.identity)===JSON.stringify(m.identity));}
 eq("custody.selected_source",AC.selection.source,A.source);eq("custody.selected_API",AC.selection.API,ident(get("API")));
 eq("author.report_counts",[AReport.counts.checks,AReport.counts.passed,AReport.counts.failed],[433,433,0]);
 eq("author.report_saved_identity",ARepro.report,ident(get("AUTHOR_REPORT")));
 eq("author.report_reproduced_identity",ARepro.reproduced,ident(get("AUTHOR_REPORT")));
 const banned=/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/;
 yes("source.no_admitted_or_unavailable_tactics",!banned.test(mask));
 eq("execution.explicit",{lean:A.execution.lean,native:A.execution.native,host:A.execution.host,provider:A.execution.provider,ref:A.execution.ref,enumeration:A.execution.enumeration},{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0});
 const failures=checks.filter(x=>!x.pass);
 return {schema:"R473_INDEPENDENT_FOCUSED_REPORT_V1",status:failures.length?"FINDINGS_OPEN":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selection:{source:A.source,public:A.public,full:A.full,API:ident(get("API"))},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,fresh_declarations:10,fresh_interfaces:48,inherited_complete_contracts:401,total_contracts:411,parent_assertions:639,public:C.public,full:C.full,math_topics:30,exceptional_fields:40,author_members:15,author_report:433},checks,failures,scope:"Focused new-source/interface proof review with exact closed correctedR472 reuse. Both A3/Q3 and A12/Q3 survive; only normalQ12 is excluded, Q8 has full FlatNine/TenPhaseMiddle. No new traversal or full-history occurrence.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};