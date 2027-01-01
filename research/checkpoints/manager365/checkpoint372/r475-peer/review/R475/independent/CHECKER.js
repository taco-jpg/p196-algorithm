"use strict";
return function reviewR475(I) {
 const get=k=>{if(typeof I[k]!=="string")throw Error("Missing "+k);return I[k];},obj=k=>JSON.parse(get(k));
 const Z=obj("HELPERS"),H=Function(Z.H)(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(get("PARSER"))();
 const cache=new Map(),ident=s=>{if(!cache.has(s))cache.set(s,H.ident(s));return cache.get(s);};
 const checks=[],yes=(name,ok,details)=>checks.push({name,passed:!!ok,...(details===undefined?{}:{details})}),eq=(name,a,b)=>yes(name,JSON.stringify(a)===JSON.stringify(b));
 const clean=x=>x===null?null:x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd(),norm=x=>x.replace(/\s+/g," ").trim();
 const M=obj("INPUTS"),C=obj("CONFIG"),A=obj("API"),PA=obj("PARENT_API"),S=obj("SUPPLY"),V=obj("INVERSE"),math=obj("MATH"),src=get("SOURCE"),roles=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 for(const item of M.inputs)eq("identity."+item.role,ident(get(item.role)),item.identity);
 const props=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"],canonical=d=>props.map(k=>d[k]);
 const own=A.declarations,named=n=>{const ds=[...own,...A.used_contracts].filter(d=>d.name===n);if(ds.length!==1)throw Error("contract "+n+" "+ds.length);return ds[0];};
 eq("fresh.inventory",own.map(d=>[d.name,d.kind,d.arity]),C.own.map(d=>[d.name,d.kind,d.arity]));
 for(const d of own){const p=E.apiDecl(src,d.name,A.source.git_blob,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);eq("fresh.complete."+d.name,canonical(p),canonical(d));eq("fresh.literal_slice."+d.name,src.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 eq("inherited.complete_records",A.used_contracts,[...PA.used_contracts,...PA.declarations]);
 eq("inherited.inventory",[own.length,A.used_contracts.length,own.length+A.used_contracts.length],[9,421,430]);
 for(const x of C.interfaces){const d=named(x.name),role=roles.get(x.owner);yes("interface.owner."+x.name,typeof role==="string");const body=get(role),p=E.apiDecl(body,x.name,x.owner,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);eq("interface.full."+x.name,canonical(p).slice(0,12),canonical(d).slice(0,12));yes("interface.literal."+x.name,body.includes(d.declaration));}
 for(let n=0;n<5;n++){eq("private.literal."+own[n].name,own[n].declaration,PA.declarations[n].declaration);eq("private.metadata."+own[n].name,A.copied_private[n],{name:own[n].name,donor_owner:PA.source.git_blob,declaration_literal:true});}
 function splitTop(s,token){const out=[];let depth=0,start=0;for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))depth++;else if(")]}⟩".includes(s[n]))depth--;else if(depth===0&&s.startsWith(token,n)){out.push(s.slice(start,n).trim());n+=token.length-1;start=n+1;}}out.push(s.slice(start).trim());return out;}
 function trimOuter(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,all=true;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;if(s[n]===")")d--;if(d===0&&n<s.length-1){all=false;break;}}if(!all)break;s=s.slice(1,-1).trim();}return s;}
 const point=named(C.point),local=named(C.local),data=named(C.data),main=named(C.main),pp=named(C.parent_point),pl=named(C.parent_local),pd=named(C.parent_data),pm=named(C.parent_main);
 const pointParts=splitTop(point.body,"∧"),guards=splitTop(trimOuter(pointParts[1]),"→"),leaf=splitTop(trimOuter(guards[2]),"∧");
 eq("leaf.parent_first",pointParts[0],C.parent_point+" L W P J a r u v q h p g b c e f i s j");
 eq("leaf.guards",guards.slice(0,2),C.actual_new_guards);eq("leaf.field_count",leaf.length,26);
 for(let n=0;n<26;n++){eq("leaf.field."+n,norm(leaf[n]),norm(C.expected_fields[n]));eq("supply.field."+n,[S.fields[n].index,norm(S.fields[n].field)],[n+1,norm(C.expected_fields[n])]);}
 const final=/exact ⟨(seventeen,[\s\S]*?)⟩\s*$/.exec(local.body);
 yes("leaf.final_constructor_present",!!final);eq("leaf.final_constructor_order",final[1].split(",").map(x=>x.trim()),C.final_proof_names);
 const pg=splitTop(trimOuter(splitTop(pp.body,"∧")[1]),"→"),pf=splitTop(trimOuter(pg[2]),"∧");
 eq("parent.retained_guards",pg.slice(0,2),C.actual_new_guards);eq("parent.all46_fields",pf.map(norm),C.parent_fields.map(norm));
 const bound=/rcases predecessorSupply qOneHere aTwelveHere with\s*⟨([\s\S]*?)⟩/.exec(local.body);yes("parent.extraction_present",!!bound);eq("parent.extraction_order",bound[1].split(",").map(x=>x.trim()),C.parent_proof_names);
 eq("endpoint.original17_binders",main.binders,pm.binders);eq("endpoint.original17_args",main.args,pm.args);
 eq("endpoint.whole_parent_type",main.type,"("+pm.type+") ∧\n    "+C.data+" L W P J a r u v q h p g b c e f");
 eq("endpoint.quantified_guard_body",data.body,pd.body.replaceAll(C.parent_point,C.point));
 eq("endpoint.local_only_parent",local.binders,pl.binders.replace("EighteenPriorEightOnePhysicalMiddleAt",C.parent_point));
 eq("endpoint.local_calls",main.body.split("exact "+C.local).length-1,1);eq("endpoint.parent_calls",main.body.split("have retained := "+C.parent_main).length-1,1);
 eq("endpoint.adapter_literal",main.body,pm.body.replace("seventeen_high_eighteen_prior_eight_one_physical_middle",C.parent_main).replace("actual_exceptional_twelve_predecessor",C.local));
 eq("supply.local_header",S.local_header,local.header);eq("supply.raw_header",S.raw17_header,main.header);eq("supply.guards",S.conditional_guard,C.actual_new_guards);eq("supply.no_new_input",S.new_caller_input,false);
 const prefix=pl.body.slice(0,pl.body.indexOf("  refine ⟨saved, ?_⟩")).replace("  rcases old with ⟨parent, physicalSupply⟩","  rcases old with ⟨middle, predecessorSupply⟩\n  rcases middle with ⟨parent, physicalSupply⟩");
 yes("supply.literal_parent_extraction",local.body.startsWith(prefix));
 eq("math.topics",math.topics.length,30);for(const t of math.topics)yes("math.source_anchor."+t.topic,src.includes(t.needle));
 for(const [a,b]of C.order)yes("physical.order."+a+"→"+b,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 const room=local.body.indexOf(C.room);yes("room.present",room>=0);for(const x of ["have bcV :=","have ccV :=","have ecV :=","have fcV :=","have fTTransition","have rcV :=","have ucV :=","have vcV :=","have acV :=","have aTTransition"])yes("room.before."+x,local.body.indexOf(x)>room);
 for(const line of ["have deepPrevious : (s - 12) - 1 = s - 13 := by omega","have deepNext : s - 13 + 1 = s - 12 := by omega","have fRefDeep : J - 1 - (s - 13) = J - (s - 12) := by omega","have aRefDeep : L - 1 - (s - 13) = L - (s - 12) := by omega"])yes("indices."+line,local.body.includes(line));
 for(const line of ["rw [mapF (s - 12) (by omega), lastNext, deepPrevious] at fcV","rw [deepNext, fRefDeep] at fTTransition","rw [mapA (s - 12) (by omega), lastNext, deepPrevious] at acV","rw [deepNext, aRefDeep] at aTTransition"])yes("physical.shared_index."+line,local.body.includes(line));
 yes("physical.R9_upper_inside_branch",local.body.indexOf("rcases nine with")<local.body.indexOf("have rVUpperOne"));
 yes("physical.A5_cut_tuple",local.body.includes("rcases five with ⟨aVFive, aWLowZero, aVBackZero⟩"));
 yes("physical.A14_cut_tuple",local.body.includes("rcases fourteen with ⟨aVFourteen, aWLowOne, aVBackOne⟩"));
 yes("physical.F_boundary",local.body.includes("rw [atThree, fThree] at fTFourteen"));
 yes("physical.actual_UV",local.body.includes("true_uv_at W u v q (s - 12)\n    au av endU endV mapU mapV (by omega)"));
 yes("physical.F_ordinary_not_fixed",leaf.includes("carry f (s - 13) ≤ 1")&&!leaf.some(x=>/^carry f \(s - 13\) = /.test(x)));
 yes("physical.no_phase_cast",!local.body.includes("TenCarryPhaseAt"));
 yes("physical.no_new_transport",!/(?:reversed_h_to_existing_exit|one_ten_to_existing_exit|ten_phase_to_existing_exit)\s/.test(local.body));
 yes("compatibility.tokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|Nat\.find/.test(R.maskLeanPreservingLength(src)));
 const pub=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodyCounts=bs=>{const t=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,r=bs.filter(b=>b.proof.startsWith("funext ")).length,c=bs.filter(b=>b.proof.startsWith("constructor")).length;return[t+r+c,t,r,c];};
 eq("audit.public_inventory",[pub.length,pub.reduce((s,b)=>s+b.args.length,0),bodyCounts(pub)[0]],C.public);
 eq("audit.full_inventory",[full.length,full.reduce((s,b)=>s+b.args.length,0),bodyCounts(full)[0]],C.full);eq("audit.full_bodies",bodyCounts(full),[372,366,5,1]);
 eq("audit.parent_count",parent.length,647);eq("audit.all647_parent_assertions",full.slice(0,647).map(b=>b.block),parent.map(b=>b.block));
 const publicOwn=own.filter(d=>!d.declaration.startsWith("private "));
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pub[n],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;
 eq("audit.new_complete."+d.name,[b.query,b.binders,b.args,b.type,b.proof],[d.qualified,d.binders,d.args,type,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")]);
 yes("audit.own_namespace."+d.name,b.opens.includes(d.namespace));eq("audit.appended."+d.name,full[647+n].block,b.block);}
 for(const role of ["PUBLIC","FULL"]){const text=get(role),masked=R.maskLeanPreservingLength(text);eq("audit.mask_length."+role,masked.length,text.length);const imports=[...masked.matchAll(/^import /gm)].map(m=>m.index),first=masked.search(/^(?:open |set_option |example|#print)/m);yes("audit.leading_header."+role,imports.length>0&&imports.every(i=>i<first));yes("audit.autoImplicit."+role,masked.includes("set_option autoImplicit false"));yes("audit.async."+role,masked.includes("set_option Elab.async false"));eq("audit.query_count."+role,[...text.matchAll(/^#print axioms /gm)].length,role==="PUBLIC"?4:651);}
 const generated=Function(get("AUDIT_GENERATOR"))()({HELPERS:get("HELPERS"),SOURCE:src,PARENT_FULL:get("PARENT_FULL")});eq("audit.generated_public",generated.public,get("PUBLIC"));eq("audit.generated_full",generated.full,get("FULL"));
 eq("inverse.source_body",V.source_operation.body,src);eq("inverse.source_pieces",V.source_operation.pieces.map(x=>x.body).join(""),src);eq("inverse.public",V.public_body,get("PUBLIC"));
 yes("inverse.suffix",get("FULL").endsWith(V.full_inverse.suffix));const stripped=get("FULL").slice(0,-V.full_inverse.suffix.length);eq("inverse.parent_recovered",V.full_inverse.parent_import+stripped.slice(V.full_inverse.selected_import.length),get("PARENT_FULL"));
 const AC=obj("AUTHOR_COMPLETE"),AR=obj("AUTHOR_RECEIPT");eq("custody.author_members",AC.members.length,18);for(const m of AC.members){eq("custody.member."+m.role,ident(m.body),m.identity);const row=AR.members.find(x=>x.role===m.role);yes("custody.receipt."+m.role,!!row&&JSON.stringify(row.identity)===JSON.stringify(m.identity));}
 eq("custody.complete_identity",ident(get("AUTHOR_COMPLETE")),AR.complete);
 const PJ=obj("PARENT_PEER_JOIN"),PD=obj("PARENT_PEER_DECISION"),PC=obj("PARENT_PEER_COMPLETE"),PR=obj("PARENT_PEER_RECEIPT");
 eq("dependency.parent_source",PJ.parent,PA.source);eq("dependency.child_source",PJ.child,A.source);eq("dependency.decision",PJ.decision,ident(get("PARENT_PEER_DECISION")));eq("dependency.complete",PJ.complete,ident(get("PARENT_PEER_COMPLETE")));eq("dependency.receipt",PJ.receipt,ident(get("PARENT_PEER_RECEIPT")));eq("dependency.status",PD.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("dependency.selected_parent",PD.selected.source,PA.source);eq("dependency.peer_members",PC.members.length,11);
 for(const m of PC.members)eq("dependency.peer_member."+m.role,ident(m.body),m.identity);eq("dependency.receipt_complete",PR.complete,ident(get("PARENT_PEER_COMPLETE")));
 const O=obj("PARENT_JOIN_OBSERVER");eq("observer.exact_key",O.resolution.actual_key,"API");eq("observer.old_expectation",O.resolution.incorrect_expectation,"api");eq("observer.source_unchanged",O.source,A.source);eq("observer.no_native",O.native,0);
 eq("author.report",[obj("AUTHOR_REPORT").checks,obj("AUTHOR_REPORT").passed,obj("AUTHOR_REPORT").failed],[383,383,0]);eq("scope.pending_history",A.scope.parent_peer,"R474_PENDING_AT_CONSTRUCTION");eq("scope.no_new_input",A.scope.new_caller_binder,false);eq("scope.no_new_transport",A.scope.new_transport,false);eq("scope.no_exceptional_exclusion",A.scope.exceptional_arm_excluded,false);eq("scope.actual_UV",A.scope.full_actual_UV,true);eq("scope.native",A.execution.native,0);
 const OC=obj("OBSERVER_CORRECTION");let forward=get("ORIGINAL_CHECKER"),reverse=get("CHECKER");for(const e of OC.edits){eq("observer.forward_unique."+e.index,forward.split(e.before).length-1,1);forward=forward.replace(e.before,e.after);}for(const e of [...OC.edits].reverse()){eq("observer.reverse_unique."+e.index,reverse.split(e.after).length-1,1);reverse=reverse.replace(e.after,e.before);}eq("observer.forward",forward,get("CHECKER"));eq("observer.reverse",reverse,get("ORIGINAL_CHECKER"));eq("observer.original_result",[obj("ORIGINAL_REPORT").counts.checks,obj("ORIGINAL_REPORT").counts.passed,obj("ORIGINAL_REPORT").counts.failed],[349,343,6]);eq("observer.source_fixed",OC.selected_source,A.source);
 const failures=checks.filter(x=>!x.passed);
 return{schema:"R475_INDEPENDENT_FOCUSED_REPORT_V1",status:failures.length?"CHANGES_REQUESTED_OR_OBSERVER_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selection:{source:A.source,public:A.public,full:A.full,api:ident(get("API"))},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,fresh_declarations:9,fresh_interfaces:C.interfaces.length,inherited_complete_contracts:421,total_contracts:430,parent_assertions:647,public:C.public,full:C.full,math_topics:30,new_fields:26,author_members:18,author_report:383},checks,failures,scope:"Fresh R475 actual proof/interface review; closed R474 reused. Both guarded R9 alternatives are excluded; R4/A0 remains with full actual B/C/E/F and UV constraints. No exceptional-arm exclusion or new traversal.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};