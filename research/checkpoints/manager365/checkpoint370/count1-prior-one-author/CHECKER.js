function verifySeventeenPriorOne(manifest,blobs,helperText){
const {H,P}=Function(helperText)();const checks=[];
const check=(name,ok)=>checks.push({name,passed:ok===true});
const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
const ids=Object.fromEntries(manifest.inputs.map(x=>[x.role,x.identity]));
const body=role=>{const p=ids[role]?.git_blob;if(!p||typeof blobs[p]!=="string")throw Error("Missing exact input "+role);return blobs[p];};
const json=role=>JSON.parse(body(role));
for(const x of manifest.inputs){check("input.present."+x.role,typeof blobs[x.identity.git_blob]==="string");eq("input.identity."+x.role,H.ident(body(x.role)),x.identity);}
eq("helper.exact",H.ident(helperText),ids.helpers);
const s=body("source"),a=json("api"),ps=body("parent_source"),pa=json("parent_api"),f=body("full"),pf=body("parent_full"),pub=body("public"),gen=json("generator"),inv=json("inverse"),supply=json("supply"),argument=json("argument"),history=json("history");
const ds=a.declarations,used=a.used_contracts,pds=pa.declarations,own=ds.filter(d=>!d.header.startsWith("private "));
for(const k of ["source","public","full","generator"])eq("selected."+k,a[k],ids[k]);
eq("fresh.count",ds.length,8);eq("public.count",own.length,5);
const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
for(const d of ds){const v=P.apiDecl(s,d.name,ids.source.git_blob);for(const k of fields)eq("fresh."+d.name+"."+k,d[k],v[k]);eq("fresh.slice."+d.name,s.slice(d.offset,d.offset+d.declaration.length),d.declaration);eq("fresh.arguments."+d.name,P.binderArgs(d.binders),d.args);}
const inherited=pds.concat(pa.used_contracts);eq("inherited.count",used.length,375);inherited.forEach((d,i)=>eq("inherited.literal."+i+"."+d.qualified,used[i],d));
eq("contract.total",ds.length+used.length,383);eq("contract.owners",new Set(ds.concat(used).map(d=>d.owner)).size,77);
const ns=s.match(/^namespace (.+)$/m)[1],pns=ps.match(/^namespace (.+)$/m)[1],imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
eq("module.path",a.module_path,"P196."+ns);eq("module.literal",a.module,a.module_path);eq("namespace.literal",a.namespace,ns);eq("import.single",imports.length,1);eq("import.literal",imports[0],pa.module_path);eq("import.record.module",a.direct_imports[0].module,imports[0]);eq("import.record.path",a.direct_imports[0].module_path,imports[0]);eq("import.record.namespace",a.direct_imports[0].namespace,pns);eq("import.owner",a.direct_imports[0].source,ids.parent_source);
check("namespace.parent_open",s.includes("\nopen "+pns+"\n"));check("namespace.bad_opener_absent",!s.includes("\nopen P196."+pns+"\n"));check("namespace.matching_end",s.trimEnd().endsWith("end "+ns));eq("namespace.single",[...s.matchAll(/^namespace /gm)].length,1);eq("end.single",[...s.matchAll(/^end /gm)].length,1);
eq("copies.count",a.copied_private.length,3);for(const c of a.copied_private){const d=ds.find(d=>d.name===c.name),pd=pds.find(d=>d.name===c.name);eq("copy.literal."+c.name,d.declaration,pd.declaration);eq("copy.identity."+c.name,H.ident(d.declaration),c.declaration_identity);eq("copy.parent_offset."+c.name,pd.offset,c.parent_offset);eq("copy.selected_offset."+c.name,d.offset,c.selected_offset);eq("copy.parent_owner."+c.name,c.parent,ids.parent_source);}
eq("inverse.copies",inv.exact_copies,a.copied_private);eq("inverse.source",inv.source,ids.source);eq("inverse.parent",inv.parent,ids.parent_source);check("inverse.parent_unchanged",inv.parent_unchanged===true);
eq("inverse.source_reconstruction",inv.source_parts.map(x=>x.kind==="literal"?x.text:pds.find(d=>d.name===x.name).declaration).join(""),s);
const end=ds.at(-1),pend=pds.at(-1),data=ds.find(d=>d.name==="SeventeenHighEighteenKappaZeroTwelveSeventeenPriorOneData"),pdata=pds.find(d=>d.name==="SeventeenHighEighteenKappaZeroTwelveBackwardData");
eq("original17.binders",end.binders,pend.binders);eq("original17.args",end.args,pend.args);eq("original17.arity",end.arity,17);eq("original17.full_parent_first",end.type,inv.endpoint.prefix+pend.type+inv.endpoint.suffix);eq("original17.inverse_type",end.type,inv.endpoint.new_type);eq("original17.inverse_old",pend.type,inv.endpoint.old_type);
eq("data.binders",data.binders,pdata.binders);eq("data.before",inv.data_adapter.before,pdata.declaration);eq("data.after",inv.data_adapter.after,data.declaration);let forward=inv.data_adapter.before;for(const [b,c] of inv.data_adapter.replacements)forward=forward.replaceAll(b,c);eq("data.forward",forward,inv.data_adapter.after);let reverse=inv.data_adapter.after;for(const [b,c] of [...inv.data_adapter.replacements].reverse())reverse=reverse.replaceAll(c,b);eq("data.reverse",reverse,inv.data_adapter.before);
eq("public.generator_examples",gen.public_examples,own.map(d=>({qualified:d.qualified,text:P.publicExample(d)})));eq("public.generated",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix,pub);eq("full.generated",gen.full_prefix+pf+gen.full_suffix,f);eq("full.inverse",inv.audit.prefix+pf+inv.audit.suffix,f);eq("generator.parent",gen.parent_full,ids.parent_full);eq("generator.source",gen.source,ids.source);
const ab=P.assertionBlocks(pub),fb=P.assertionBlocks(f),pb=P.assertionBlocks(pf);eq("assertions.public",ab.length,5);eq("assertions.full",fb.length,704);eq("assertions.parent",pb.length,699);pb.forEach((b,i)=>eq("inherited.assertion."+i,fb[i],b));own.forEach((d,i)=>{eq("own.public."+d.name,ab[i],P.publicExample(d));eq("own.full."+d.name,fb[pb.length+i],P.publicExample(d));});
function header(x){let closed=false,leading=0,late=0;for(const l of P.scanLean(x).split("\n")){const t=l.trim();if(!t)continue;if(/^import\s/.test(t)){if(closed)late++;else leading++;}else if(t!=="prelude")closed=true;}return{leading,late};}
eq("header.source",header(s),{leading:1,late:0});eq("header.public",header(pub),{leading:1,late:0});eq("header.full",header(f),{leading:115,late:0});
for(const [name,t]of[["source",s],["public",pub],["full",f]]){check(name+".autoImplicit_false",/^set_option autoImplicit false$/m.test(t));check(name+".async_false",/^set_option Elab\.async false$/m.test(t));}
check("public.namespace_before_assertion",pub.indexOf("open "+ns+"\n")<pub.indexOf("\nexample "));check("full.namespace_before_own",gen.full_suffix.indexOf("open "+ns+"\n")<gen.full_suffix.indexOf("\nexample "));
const queries=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);eq("queries.source",queries(s),own.map(d=>d.qualified));eq("queries.public",queries(pub),own.map(d=>d.qualified));eq("queries.full",queries(f),queries(pf).concat(own.map(d=>d.qualified)));
function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}
eq("counts.public",auditCounts(pub,P),{assertions:5,arguments:70,terminal:3,recursive:0,constructor:0,complete_bodies:3});eq("counts.full",auditCounts(f,P),{assertions:704,arguments:8090,terminal:402,recursive:5,constructor:1,complete_bodies:408});eq("counts.api",a.counts,{own:8,inherited:375,total_contracts:383,owners:77,public:[5,70,3],full:[704,8090,408],terminal_subset:402});
check("source.no_unsupported_or_placeholder",!/\b(?:sorry|admit|axiom|by_contra|native_decide)\b/.test(P.scanLean(s)));
const local=ds.find(d=>d.name==="actual_count_one_twelve_seventeen_prior_one");
eq("raw15.inputs",local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","room","known"]);
const anchors=[
["same_parent","refine ⟨known, ?_⟩"],["guard","intro qFTen qWSeventeen"],["good_arm","· exact completed"],
["intrinsic13","have thirteen : 13 ≤ s := by omega"],["z_positive","have zPositive : 0 < s - 10 := by omega"],["y_positive","have yPositive : 0 < s - 11 := by omega"],["x_positive","have xPositive : 0 < s - 12 := by omega"],["prior_room","have priorRoomA : s - 13 < L := by omega"],
["R_z","rw [mapR (s - 10) zRoomW, zNext, rWLow, rWBack] at rZ"],["U_z","rw [mapU (s - 10) zRoomW, zNext, uWLow, uWBack] at uZ"],["V_z","rw [mapV (s - 10) zRoomW, zNext, vWLow, vWBack, qZSix] at vZ"],
["A_z","have aZForward := actual_growing_eq L a (s - 10) aa endA zPositive zRoomA"],["A_y_quotients","rcases aYPrior with ⟨aYOrd, aYRef⟩"],["A_y_alias","have aYPorts :"],
["A_y","have aYForward := actual_growing_eq L a (s - 11) aa endA yPositive yRoomA"],["A_x_quotients","rcases aXPrior with ⟨aXOrd, aXRef⟩"],["R_y_bound","have rYBound : r (s - 11) ≤ 9 := by omega"],
["y_RUV","have yPorts :"],["HP_w","have wHPCuts :"],["HP_z","have hZModes : h (s - 10) = 11 ∨ h (s - 10) = 14 := by omega"],
["Q_w_outer","have wQOuter : W - (s - 9) + 1 = W - (s - 10) := by omega"],["Q_z_outer","have zQOuter : W - (s - 10) + 1 = W - (s - 11) := by omega"],
["Q_w_actual","rw [GrowingAdjacentTransition, wNext, wPrevious, wQOuter, wQInner,"],["Q_z_actual","rw [GrowingAdjacentTransition, zNext, zPrevious, zQOuter, zQInner,"],
["Q_y_five","have qYFive : q (s - 11) = 5 := by omega"],["U_y_one","have uYLowOne : carry u (s - 11) = 1 := by omega"],["A_x_alias","have aXPorts :"],
["A_x_actual","have aXForward := actual_growing_eq L a (s - 12) aa endA xPositive xRoomA"],["A_prior_quotients","rcases aPrior with ⟨aPriorOrd, aPriorRef⟩"],["R_x_bound","have rXBound : r (s - 12) ≤ 9 := by omega"],
["R_x_actual","rw [mapR (s - 12) xRoomW, xNext, rYLowOne, rYBackOne] at rX"],["U_x_actual","rw [mapU (s - 12) xRoomW, xNext, uYLowOne] at uX"]];
for(const[n,t]of anchors)check("source.actual."+n,local.body.includes(t));
for(const[b,c]of[["have thirteen","have rZ :="],["have zPositive","have aZForward"],["have yPositive","have aYForward"],["have xPositive","have aXForward"],["have aYPrior","have aYPorts"],["have aXPrior","have rYBound"],["have aXPrior","have aXPorts"],["have aPrior :=","have rXBound"],["have qYFive","have uYLowOne"]])check("source.order."+b+"."+c,local.body.indexOf(b)>=0&&local.body.indexOf(b)<local.body.indexOf(c));
const ea=["have retained := seventeen_high_eighteen_kappa_zero_twelve_backward_phase","refine ⟨retained, ?_⟩","supplied.2 count positive bounded walk eighteen","refine ⟨known.1, known.2.1, ?_⟩","have current := exactEntry.2.2 qNTen qETwelve","have lastA := incoming.1.1.2.2.1","have room := lastA.2.1","old.1.1.1 room current"];
for(const t of ea)check("endpoint."+t,end.body.includes(t));
eq("endpoint.parent_call_once",end.body.split(ea[0]).length-1,1);check("endpoint.no_new_before_call",!/\bbefore\s+\(/.test(end.body));eq("supply.inputs.raw",supply.raw_inputs,local.args);eq("supply.inputs.original",supply.original_inputs,end.args);eq("supply.contract_count",supply.full_contracts.length,16);for(const r of supply.full_contracts){const d=used.find(d=>d.qualified===r.qualified);check("supply.contract.present."+r.name,!!d);if(d){eq("supply.contract.hash."+r.name,H.ident(JSON.stringify(d)),r.record_identity);eq("supply.contract.owner."+r.name,d.owner,r.owner);eq("supply.contract.arity."+r.name,d.arity,r.arity);}}
eq("argument.topics",argument.topics.length,35);check("argument.unique",new Set(argument.topics.map(t=>t.name)).size===35);check("argument.uncompiled",argument.topics.every(t=>t.status==="SOURCE_ARGUMENT_UNCOMPILED"));eq("supply.joins",supply.actual_joins.length,15);eq("supply.no_before",supply.no_new_before_band,true);eq("supply.no_traversal",supply.no_new_traversal,true);
const pd=json("parent_peer_decision"),pc=json("parent_peer_complete"),pr=json("parent_peer_receipt"),join=json("parent_join");
eq("parent.closed",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("parent.source",pd.source,ids.parent_source);eq("parent.api",pd.api,ids.parent_api);eq("parent.full",pd.full,ids.parent_full);eq("parent.report.passed",pd.checks.passed,654);eq("parent.report.total",pd.checks.total,654);
eq("parent.receipt.complete",pr.complete,ids.parent_peer_complete);eq("parent.receipt.decision",pr.decision,ids.parent_peer_decision);for(const m of pc.members)eq("parent.member."+m.path,H.ident(m.body),m.identity);
eq("parent.join.complete",join.peer.complete,ids.parent_peer_complete);eq("parent.join.receipt",join.peer.receipt,ids.parent_peer_receipt);eq("parent.pending_history",a.parent.source_peer_at_construction,"ROOT_REVIEW_PENDING");eq("parent.join.status",join.status,"ADDITIVE_SOURCE_PEER_CLOSED_UNCOMPILED");
for(const[n,o]of[["api",a],["supply",supply],["argument",argument],["history",history],["manifest",manifest]])for(const k of["native","lean","host","provider","ref","enumeration"]){check("execution.required."+n+"."+k,Object.prototype.hasOwnProperty.call(o.execution,k));eq("execution.zero."+n+"."+k,o.execution[k],0);}
const failed=checks.filter(c=>!c.passed);
return{schema:"p196-kappa-zero-twelve-seventeen-prior-one-check-report-v1",status:failed.length?"FAIL_DATA_SOURCE_CHECKS":"PASS_DATA_SOURCE_CHECKS_UNCOMPILED",source:ids.source,passed:checks.length-failed.length,total:checks.length,failed,checks,counts:{fresh:8,inherited:375,total_contracts:383,owners:77,public:[5,70,3],full:[704,8090,408],terminal_subset:402,topics:35,inputs:manifest.inputs.length},execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0},qualification:"Executed JavaScript source/API/identity checks only; no Lean elaboration, tactic execution, global exclusion or native admission."};
}