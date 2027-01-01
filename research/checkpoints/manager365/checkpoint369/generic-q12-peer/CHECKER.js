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
return function independent3998(inputs,manifest){
 const {H,P}=Function(inputs.helper)(),checks=[];
 const add=(name,condition,detail)=>checks.push({name,ok:condition===true,...(condition===true?{}:{detail:detail??null})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=r=>H.ident(inputs[r]),json=r=>JSON.parse(inputs[r]);
 for(const e of manifest.inputs){
  add("input."+e.role+".required",Object.prototype.hasOwnProperty.call(inputs,e.role)&&typeof inputs[e.role]==="string");
  if(typeof inputs[e.role]==="string"){const got=id(e.role);for(const k of ["bytes","sha256","git_blob"])add("input."+e.role+"."+k,got[k]===e.identity[k],{expected:e.identity[k],actual:got[k]});}
 }
 const source=inputs.source,api=json("api"),parent=json("parentAPI"),gen=json("generator"),inv=json("inverse"),math=json("math"),contracts=json("contracts"),history=json("history"),arg=json("argument"),ns="Direct196Nongrowth.TwoEntryEarlierSeventeenOneTwelveBands";
 const ownNames=[...source.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),own=ownNames.map(n=>P.apiDecl(source,n,id("source").git_blob));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"],inherited=[...parent.declarations,...parent.used_contracts],closed=json("parentContracts");
 add("own.count",own.length===7);add("API.own_count",api.declarations.length===7);add("API.inherited_count",api.used_contracts.length===52);
 for(const r of ["source","public","full","generator"])add("API."+r,same(api[r],id(r)));
 add("API.direct_import.module",api.direct_import.module==="P196.Direct196Nongrowth.TwoEntryEarlierSeventeenOneThreeExclusion");add("API.direct_import.source",same(api.direct_import.source,id("parentSource")));
 for(let i=0;i<own.length;i++)for(const k of fields){add("own."+own[i].name+"."+k,same(own[i][k],api.declarations[i]?.[k]));add("contract.own."+own[i].name+"."+k,same(own[i][k],contracts.own[i]?.[k]));}
 const oldClosed=[...closed.own,...closed.inherited];
 for(let i=0;i<inherited.length;i++)for(const k of fields){add("inherited."+i+"."+k,same(inherited[i][k],api.used_contracts[i]?.[k]));add("closed_parent."+i+"."+k,same(inherited[i][k],oldClosed[i]?.[k]));add("contract.inherited."+i+"."+k,same(inherited[i][k],contracts.inherited[i]?.[k]));}
 add("contracts.total",contracts.counts.total===59&&contracts.own.length+contracts.inherited.length===59);
 add("contracts.owners",new Set([...own,...inherited].map(d=>d.owner)).size===20&&api.counts.owners===20);
 for(const n of ["Cell","actual_ng_cell","actual_growing_eq"]){
  const fresh=own.find(x=>x.name===n),old=parent.declarations.find(x=>x.name===n),copy=inv.private_copies.find(x=>x.name===n);
  add("donor."+n+".literal",fresh.declaration===old.declaration);add("donor."+n+".record",copy.declaration===fresh.declaration&&copy.parent_owner===id("parentSource").git_blob);
  add("donor."+n+".offsets",source.slice(copy.source_offset,copy.source_offset+copy.declaration.length)===copy.declaration&&inputs.parentSource.slice(copy.parent_offset,copy.parent_offset+copy.declaration.length)===copy.declaration);
 }
 function strip(t){t=t.trim();while(t[0]==="("){let d=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")d++;else if(t[i]===")")d--;if(d===0){end=i;break;}}if(end!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
 function split(t){t=strip(t);let d=0;for(let i=0;i<t.length;i++){if("([{".includes(t[i]))d++;else if(")]}".includes(t[i]))d--;else if(t[i]==="∧"&&d===0)return[t.slice(0,i).trim(),t.slice(i+1).trim()];}throw Error("conjunction boundary");}
 function project(t,path){for(const n of path)t=split(t)[n-1];return strip(t);}
 const endpoint=own.at(-1),local=own.find(d=>d.name==="actual_earlier_seventeen_one_twelve_bands"),oldEnd=parent.declarations.find(d=>d.name==="earlier_q_one_backward_seventeen_one_three_excluded");
 const original20=["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"],local19=["L","W","P","a","r","u","v","q","h","p","g","w","system","lower","room","known","atE","atT","qTwelve"];
 add("endpoint.binders_literal",endpoint.binders===oldEnd.binders);add("endpoint.original20",same(endpoint.args,original20)&&same(api.original20,original20));add("local.original19",same(local.args,local19)&&same(api.local19,local19));add("endpoint.parent_first",strip(split(endpoint.type)[0])===strip(oldEnd.type));add("endpoint.parent_record",same(api.parent.endpoint,oldEnd));
 const physical=project(oldEnd.type,[1,1,2]),base=project(oldEnd.type,[1,1,1,1]),boundary=project(base,[1,2]);
 add("projection.physical",physical==="q (4 + n - 2) = 1 →\n      EarlierSeventeenOnePreviousPhysicalAt L W P a r u v q h p g (4 + n)");
 add("projection.boundary",boundary==="EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (4 + n)");
 add("projection.lower_definition",project(inherited.find(x=>x.name==="EarlierQOneBackwardBoundaryAt").body,[1])==="7 ≤ w");
 add("projection.room_definition",project(inherited.find(x=>x.name==="EarlierQOneActualPorts").body,[2,1])==="w < L");
 add("endpoint.before_E",endpoint.body.includes("have atE := before (n - 2) eInside\n  rw [eIndex] at atE"));add("endpoint.before_T",endpoint.body.includes("have atT := before (n - 3) tInside\n  rw [tIndex] at atT"));add("endpoint.same_call",endpoint.body.includes("L W P a r u v q h p g (4 + n) system lower actual.2.1 physical atE atT qTwelve"));add("endpoint.parent_called_once",endpoint.body.split("earlier_q_one_backward_seventeen_one_three_excluded").length===2);
 function apply(text,spans){for(const x of [...spans].sort((a,b)=>b.offset-a.offset)){if(text.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("inverse span "+x.offset);text=text.slice(0,x.offset)+x.after+text.slice(x.offset+x.before.length);}return text;}
 add("inverse.source",same(inv.source,id("source")));add("inverse.before_header_identity",same(inv.endpoint_header_adapter.before,H.ident(oldEnd.header)));add("inverse.after_header_identity",same(inv.endpoint_header_adapter.after,H.ident(endpoint.header)));
 add("inverse.forward",apply(oldEnd.header,inv.endpoint_header_adapter.spans)===endpoint.header);add("inverse.reverse",apply(endpoint.header,inv.endpoint_header_adapter.reverse_spans)===oldEnd.header);add("inverse.exact_two_spans",inv.endpoint_header_adapter.spans.length===2&&inv.endpoint_header_adapter.reverse_spans.length===2);
 add("inverse.full_forward",inv.full_audit.prefix+inputs.parentFull+inv.full_audit.suffix===inputs.full);add("inverse.full_reverse",inputs.full.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length)===inputs.parentFull);
 const pub=own.filter(d=>!d.header.startsWith("private ")),examples=pub.map(d=>P.publicExample(d));
 for(let i=0;i<pub.length;i++){add("generator.example."+i+".text",gen.public_examples[i]?.text===examples[i]);add("generator.example."+i+".qualified",gen.public_examples[i]?.qualified===pub[i].qualified);add("generator.query."+i,gen.public_suffix_queries[i]==="#print axioms "+pub[i].qualified);}
 add("generator.public_exact",gen.public_prefix+examples.join("\n\n")+"\n\n"+gen.public_suffix_queries.join("\n")+"\n"===inputs.public);
 add("generator.full_exact",gen.full_prefix+inputs.parentFull+gen.full_suffix===inputs.full);add("generator.parent_identity",same(gen.parent_full,id("parentFull")));
 const ap=P.assertionBlocks(inputs.public),af=P.assertionBlocks(inputs.full),of=P.assertionBlocks(inputs.parentFull);
 add("public.assertion_count",ap.length===4);add("full.assertion_count",af.length===484);
 for(let i=0;i<4;i++){add("public.assertion."+i,ap[i]===examples[i]);add("full.own_assertion."+i,af[480+i]===examples[i]);}
 for(let i=0;i<480;i++)add("full.parent_assertion."+i,af[i]===of[i]);
 const queries=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]),fq=queries(inputs.full),pq=queries(inputs.parentFull),uq=queries(inputs.public);
 add("queries.full_count",fq.length===484);add("queries.full_unique",new Set(fq).size===484);add("queries.public",same(uq,pub.map(d=>d.qualified)));add("queries.source",same(queries(source),pub.map(d=>d.qualified)));
 for(let i=0;i<480;i++)add("queries.parent."+i,fq[i]===pq[i]);for(let i=0;i<4;i++)add("queries.own."+i,fq[480+i]===pub[i].qualified);
 function header(t){let begun=false,late=[],imports=[];for(const [i,line]of P.scanLean(t).split("\n").entries()){const p=line.trim();if(!p)continue;if(p.startsWith("import ")){imports.push({line:i+1,text:p});if(begun)late.push(i+1);}else begun=true;}return{imports,late};}
 for(const [role,expected]of [["source",1],["public",1],["full",79],["parentFull",78]]){const h=header(inputs[role]);add("header."+role+".import_count",h.imports.length===expected,{expected,actual:h.imports.length});add("header."+role+".no_late_imports",h.late.length===0);add("options."+role+".autoImplicit",/^set_option autoImplicit false$/m.test(inputs[role]));add("options."+role+".Elab_async",/^set_option Elab.async false$/m.test(inputs[role]));}
 add("namespace.open",source.includes("\nnamespace "+ns+"\n"));add("namespace.end",source.trim().endsWith("end "+ns));add("namespace.public_before_example",inputs.public.indexOf("open "+ns+"\n")<inputs.public.indexOf("example "));add("namespace.full_before_own_example",gen.full_suffix.indexOf("open "+ns+"\n")<gen.full_suffix.indexOf("example "));
 const masked=P.scanLean(source);add("source.no_by_contra",!/\bby_contra\b/.test(masked));add("source.no_sorry_admit",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(masked));add("source.no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(masked));
 const counts={public:auditCounts(inputs.public,P),full:auditCounts(inputs.full,P),parent:auditCounts(inputs.parentFull,P)};
 for(const [r,want]of [["public",[4,54,2]],["full",[484,5045,272]],["parent",[480,4991,270]]]){const c=counts[r];add("counts."+r,same([c.assertions,c.arguments,c.complete_bodies],want));}
 add("counts.full_body_split",counts.full.terminal===266&&counts.full.recursive===5&&counts.full.constructor===1);add("API.counts.public",same(api.counts.public,[4,54,2]));add("API.counts.full",same(api.counts.full,[484,5045,272]));
 add("canonical_carry_owner",inherited.find(d=>d.name==="carry")?.qualified==="DecimalDigits.carry");add("canonical_system_owner",inherited.find(d=>d.name==="EightEntrySystem")?.owner==="32e190756b755826b57422246af4c528bd66edca");
 add("math.topic_count",math.topic_count===35&&math.topics.length===35);
 for(const [i,t]of math.topics.entries())add("math.anchor."+i,source.slice(t.source_offset_utf16,t.source_offset_utf16+t.needle.length)===t.needle);
 for(const [i,t]of arg.topics.entries())add("author_argument.anchor."+i,source.slice(t.source_offset_utf16,t.source_offset_utf16+t.needle.length)===t.needle);
 add("argument.original20",same(arg.original20,original20));add("argument.local19",same(arg.local19,local19));add("math.no_candidate_findings",Array.isArray(math.concrete_candidate_findings)&&math.concrete_candidate_findings.length===0);add("history.observer_only",history.events.length===1&&history.events[0].candidate_change===false);
 for(const r of ["api","argument","math","history","contracts","recovery","parentPeer","parentReceipt","previousPeer","previousReceipt"]){const x=json(r);for(const k of ["native","lean","host","provider","ref","enumeration"])add("execution."+r+"."+k,Object.prototype.hasOwnProperty.call(x.execution??{},k)&&x.execution[k]===0);}
 const pp=json("parentPeer"),pr=json("parentReceipt"),dp=json("previousPeer"),dr=json("previousReceipt");
 add("parent.peer.status",pp.decision==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");add("parent.receipt.status",pr.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");add("parent.receipt.decision",same(pr.decision,id("parentPeer")));add("parent.receipt.source",pr.source===id("parentSource").git_blob);add("parent.receipt.api",pr.api===id("parentAPI").git_blob);add("parent.peer.source",same(pp.candidate.source,id("parentSource")));add("parent.peer.api",same(pp.candidate.api,id("parentAPI")));add("parent.peer.contracts",same(pp.independent.contracts,id("parentContracts")));add("dbed.peer.status",dp.decision==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");add("dbed.receipt.decision",same(dr.decision,id("previousPeer")));add("dbed.receipt.source",same(dr.source,id("previousSource")));
 const failures=checks.filter(x=>!x.ok);
 return{schema:"p196-independent-3998-core-comparison-report-v1",status:failures.length?"FAIL_DATA_COMPARISON":"PASS_SOURCE_API_CORE_UNCOMPILED",source:id("source"),public:id("public"),full:id("full"),api:id("api"),total:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,counts,contracts:{fresh:7,closed_parent:52,total:59,owners:20},mathematical_topics:35,scope:"Exact source/API/audit/inverse and closed-parent DATA comparisons. Mathematical inspection is separately recorded; author complete/reproduction custody is joined in the final peer. No Lean/native execution.",checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
};
