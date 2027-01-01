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
 const inv=obj("INVERSE"),OA=obj("ORIGINAL_API");
 function textOps(s,ops,label){for(let i=0;i<ops.length;i++){const o=ops[i];eq(label+"."+i+".unique",s.split(o.before).length-1,1);s=s.replace(o.before,o.after);}return s;}
 for(const [role,x] of [["SOURCE",inv.source],["PUBLIC",inv.audits.PUBLIC],["FULL",inv.audits.FULL]]){eq("inverse."+role+".base",ident(get("ORIGINAL_"+role)),x.base);eq("inverse."+role+".selected",ident(get(role)),x.selected);eq("inverse."+role+".forward",textOps(get("ORIGINAL_"+role),x.operations,role+".forward"),get(role));eq("inverse."+role+".reverse",textOps(get(role),x.inverse,role+".reverse"),get("ORIGINAL_"+role));}
 function objectOps(o,ops,label){o=JSON.parse(JSON.stringify(o));for(let i=0;i<ops.length;i++){const x=ops[i];let n=o;for(const k of x.path.slice(0,-1))n=n[k];const key=x.path.at(-1);eq(label+"."+i+".before",n[key],x.before);n[key]=x.after;}return o;}
 eq("inverse.API.base",ident(get("ORIGINAL_API")),inv.API.base);eq("inverse.API.selected",ident(get("API")),inv.API.selected);eq("inverse.API.forward",objectOps(OA,inv.API.operations,"API.forward"),A);eq("inverse.API.reverse",objectOps(A,inv.API.inverse,"API.reverse"),OA);
 eq("correction.classification",inv.classification,"SUBSTANTIVE_POINTWISE_SPECIFICATION_CORRECTION");
 eq("correction.all_nine_headers",own.map(d=>d.header),OA.declarations.map(d=>d.header));
 eq("correction.changed_declarations",own.filter((d,i)=>d.declaration!==OA.declarations[i].declaration).map(d=>d.name),["EighteenPriorEightOneTauZeroQOneAt","actual_prior_eight_one_tau_zero_q_one"]);
 eq("correction.inherited392",used,OA.used_contracts);
 const oldPub=P.blocks(get("ORIGINAL_PUBLIC")),oldFull=P.blocks(get("ORIGINAL_FULL"));
 eq("correction.public_changed_indices",oldPub.map((x,i)=>x.block===pub[i].block?null:i).filter(x=>x!==null),[0]);
 eq("correction.full_changed_indices",oldFull.map((x,i)=>x.block===full[i].block?null:i).filter(x=>x!==null),[635]);
 eq("correction.queries_literal",full.map(b=>b.query),oldFull.map(b=>b.query));
 eq("correction.binders_args_literal",full.map(b=>[b.binders,b.args]),oldFull.map(b=>[b.binders,b.args]));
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
 const math=obj("MATH");eq("math.source",math.source,A.source);eq("math.original_rejected",math.original_rejected_source,OA.source);eq("math.original_finding",math.original_finding,ident(get("FINDING")));
 for(const t of math.topics){const d=named(t.anchor.declaration);eq("math.owner."+t.topic,t.anchor.owner,A.source.git_blob);yes("math.exact_anchor."+t.topic,d.declaration.includes(t.needle));}
 function trimOuter(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let depth=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,t){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(depth===0&&s.startsWith(t,i)){out.push(s.slice(start,i).trim());start=i+t.length;i+=t.length-1;}}out.push(s.slice(start).trim());return out;}
 const or=OA.declarations.find(d=>d.name===C.record),ot=splitTop(or.body,"∧"),nt=splitTop(record.body,"∧"),oi=splitTop(trimOuter(ot[1]),"→"),ni=splitTop(trimOuter(nt[1]),"→"),of=splitTop(oi[1],"∧"),nf=splitTop(ni[1],"∧"),arms=splitTop(trimOuter(nf[2]),"∨"),low=splitTop(trimOuter(arms[0]),"∧"),high=splitTop(trimOuter(arms[1]),"∧"),norm=s=>s.replace(/\s+/g," ").trim();
 eq("record.original_parent",norm(ot[0]),norm(nt[0]));eq("record.same_guard",norm(oi[0]),norm(ni[0]));eq("record.common_two_fields",of.slice(0,2).map(norm),nf.slice(0,2).map(norm));eq("record.exact_two_arms",arms.length,2);eq("record.all27_low_fields",low.map(norm),of.slice(2).map(norm));eq("record.new_high_field_count",high.length,40);eq("record.high_fields_complete",high,obj("EXPECTED_FIELDS").high_fields);
 yes("proof.no_unilateral_A3",!local.body.includes("have aThree : a (s - 9) = 3 := by omega"));
 const initialPeer=obj("ORIGINAL_PEER_DECISION");eq("history.initial_changes_requested",initialPeer.decision,"CHANGES_REQUESTED_SOURCE_PROOF_GAP");eq("history.initial_source",initialPeer.selected.source,OA.source);eq("history.finding_preserved",obj("FINDING").candidate,OA.source);

 const failures=checks.filter(x=>!x.pass);
 return{schema:"R472_CORRECTED_SOURCE_API_REPORT_V1",status:failures.length?"SOURCE_API_FINDINGS_REMAIN":"PASS_CORRECTED_SOURCE_API_PENDING_AUTHOR_CUSTODY",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,fresh_declarations:9,changed_declarations:2,fresh_actual_interfaces:C.interfaces.length,inherited_full_contracts:392,public:C.public,full:C.full,low_fields:27,high_fields:40,math_topics:math.topics.length},checks,failures,resolved_finding:ident(get("FINDING")),qualification:"The substantive two-branch proposition is reviewed explicitly. The old A3-only assertion stays rejected; final corrected author custody is still required. No Lean parsing, compilation or occurrence claim.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};