"use strict";
return function check(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS"),H=Function(helpers.H)();
 const E=Function(helpers.E+";return {apiDecl,binderArgs};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,x)=>same(id,Boolean(x),true);
 const must=(xs,p,label)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error("Expected one "+label+"; got "+ds.length);return ds[0];};
 const api=obj("API"),pa=obj("PARENT_API"),source=req("SOURCE"),own=api.declarations,used=api.used_contracts,manifest=obj("INPUTS");
 const ownN=n=>must(own,d=>d.name===n,"own "+n),usedN=n=>must(used,d=>d.name===n,"used "+n);
 for(const x of manifest.inputs){const a=H.ident(req(x.role));for(const f of ["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,a[f],x.identity[f]);}
 same("counts.own",own.length,9);same("counts.used",used.length,283);same("counts.total",own.length+used.length,292);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,292);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,283);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,27);same("owners.contracts",ownerCount,144);
 const donor=req("R456_SOURCE");
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,H.ident(donor).git_blob);same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));}
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[591,6508,342]);same("full.body_partition",[tr,rec,con],[336,5,1]);
 same("full.parent_count",old.length,587);same("full.unique",new Set(fb.map(b=>b.query)).size,591);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[587+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));
 const point=ownN("SeventeenHighEighteenPriorEightOneSharedCutsData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_shared_cuts"),priorPoint=usedN("SeventeenHighEighteenPriorEightOneFlatData"),priorEndpoint=usedN("seventeen_high_eighteen_prior_eight_one_flat");
 same("Original17.binders",endpoint.binders,priorEndpoint.binders);same("Original17.args",endpoint.args,priorEndpoint.args);
 same("Original17.whole_parent_first",endpoint.type,"("+priorEndpoint.type+") ∧\n    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f");
 same("Original17.guard_body",point.body,priorPoint.body.replaceAll("EighteenPriorEightOneFlatAt","EighteenPriorEightOneSharedCutsAt"));
 same("Original17.single_parent_call",source.split("have retained := seventeen_high_eighteen_prior_eight_one_flat").length-1,1);
 yes("scope.no_transport_call",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat)\s+W/.test(source));
 yes("scope.no_forbidden_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(source));
 const local=ownN("actual_prior_eight_one_shared_cuts"),localBody=local.body;
 same("local.arity",local.arity,20);same("local.record_arity",ownN("EighteenPriorEightOneSharedCutsAt").arity,19);
 const splitAnd=s=>{let depth=0,start=0,out=[];for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))depth++;else if(")]}⟩".includes(s[n]))depth--;if(depth===0&&s[n]==="∧"){out.push(s.slice(start,n).trim());start=n+1;}}out.push(s.slice(start).trim());return out;};
 const entry=splitAnd(usedN("EighteenPriorEightEntryAt").body);
 same("supply.entry_field_count",entry.length,15);yes("supply.farModes_position",entry[13].startsWith("((a (s - 5) = 9"));
 same("supply.projection_13",localBody.includes("have farModes := entry"+".2".repeat(13)+".1"),true);
 const sup=obj("SUPPLY");same("supply.original17",sup.original17.binders,endpoint.binders);same("supply.whole_parent",sup.original17.whole_parent_type,priorEndpoint.type);same("supply.full_local",sup.predicate.whole_body,ownN("EighteenPriorEightOneSharedCutsAt").body);same("supply.quantified_body",sup.quantified_endpoint.whole_body,point.body);
 yes("local.room_before_A",localBody.indexOf("have room :")<localBody.indexOf("have currentA :="));
 for(const token of ["currentPrevious","currentNext","previousPrevious","previousNext","deepIndex"])yes("local.index."+token,localBody.includes("have "+token+" :"));
 for(const token of ["have currentA := actual_growing_cell L a (s - 4)","have previousA := actual_growing_cell L a (s - 5)","have deepCarry := folded_carry_transition a L (s - 6)","have rCell := actual_ng_cell W r (s - 4)","have uCell := actual_ng_cell W u (s - 4)","have vCell := actual_ng_cell W v (s - 4)"])yes("local.actual_call."+token,localBody.includes(token));
 for(const token of ["rcases farModes with nine | eighteen","rcases outerModes with low | high","carry a (s - 5) ≤ carry a (s - 4)","a (s - 5) = 9 + 9 * carry a (s - 4)","1 + carry a (s - 4) + 9 * carry f (s - 5)","r (s - 4) + 10 * carry a (L - (s - 5))"])yes("local.correlated."+token,localBody.includes(token));
 const sym=obj("SYMBOLIC"),Z=[0,0,0],C=n=>[n,0,0],add=(...vs)=>vs.reduce((a,v)=>a.map((x,i)=>x+v[i]),Z),mul=(n,v)=>v.map(x=>n*x),bary=v=>[v[0],v[0]+v[1],v[0]+v[1]+v[2]];
 same("symbolic.cells",sym.cells.length,22);same("symbolic.shared_rows",sym.shared_adjacent_cuts.length,11);same("symbolic.enumeration",sym.execution.scalar_enumeration,0);
 const bounds=[];
 for(const c of sym.cells){const p=c.ports,key=c.row+"@"+c.index;
  const bound=(n,v,max)=>{const lower=bary(v),upper=bary(add(C(max),mul(-1,v)));yes("symbolic.bound."+key+"."+n,[...lower,...upper].every(x=>x>=0));bounds.push({id:key+"."+n,lower_barycentric:lower,upper_barycentric:upper,max});};
  for(const n of ["x","y",...(c.kind==="GCell"?["previous"]:[])])bound(n,p[n],18);
  for(const n of c.kind==="Cell"?["l","h","lo","bi"]:["l","outer","lo","b","bi"])bound(n,p[n],1);
  const low=add(p.x,p.l,mul(-10,p.lo)),back=add(p.x,p.bi,mul(-10,c.kind==="Cell"?p.h:p.b));
  same("symbolic.remainder."+key+".low",low,c.ordinary_remainder);same("symbolic.remainder."+key+".back",back,c.reflected_remainder);bound("ordinary_quotient_remainder",low,9);bound("reflected_quotient_remainder",back,9);
  const residual=c.kind==="Cell"?add(p.y,mul(10,add(p.lo,p.h)),mul(-2,p.x),mul(-1,p.l),mul(-1,p.bi)):add(p.y,mul(10,add(p.lo,p.outer)),mul(-1,p.x),mul(-1,p.previous),mul(-1,p.l),mul(-1,p.b));
  same("symbolic.emission."+key,residual,Z);same("symbolic.record."+key,residual,c.emission_residual);
 }
 same("symbolic.all_bounds",bounds,sym.constraints);
 for(const row of ["A","R","U","V","Q","H","P","B","C","E","F"]){const a=must(sym.cells,c=>c.row===row&&c.index==="w-1","previous "+row),b=must(sym.cells,c=>c.row===row&&c.index==="w","current "+row);same("symbolic.shared."+row+".ordinary",a.ports.lo,b.ports.l);same("symbolic.shared."+row+".reflected",a.ports.bi,b.kind==="Cell"?b.ports.h:b.ports.b);}
 const deps=obj("DEPENDENCIES");same("dependency.parent.source",deps.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.pending",deps.parent.independent_peer,"R459_PENDING_AT_CONSTRUCTION");
 for(const pair of [["R458_PEER_COMPLETE","later_R458_peer"],["CORE_PEER_COMPLETE","later_core_peer"]]){const cp=obj(pair[0]),d=deps[pair[1]];same("dependency."+pair[0]+".identity",d.complete,H.ident(req(pair[0])));same("dependency."+pair[0]+".member_count",d.members.length,cp.members.length);for(let n=0;n<cp.members.length;n++){const m=cp.members[n];same("dependency."+pair[0]+".member."+n,H.ident(m.body),m.identity);same("dependency."+pair[0]+".join."+n,d.members[n].identity,m.identity);}}
 const topics=obj("ARGUMENT").topics;same("topics.count",topics.length,28);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R460_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,public_contracts:4,private_contracts:5,imported_contracts:283,total_contracts:292,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,72,2],full:[591,6508,342]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:api.scope};
};