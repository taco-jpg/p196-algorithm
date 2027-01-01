(function verifyP196TwelveBands(inputs, blobs, helpersText) {
 const {H,P}=Function(helpersText)(),checks=[];
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b)});
 const ok=(id,v)=>checks.push({id,pass:!!v});
 const textOf=k=>{const r=inputs.entries.find(x=>x.label===k);if(!r||typeof blobs[r.identity.git_blob]!=="string")throw Error("missing input "+k);return blobs[r.identity.git_blob];};
 const jsonOf=k=>JSON.parse(textOf(k));
 for(const r of inputs.entries){const b=blobs[r.identity.git_blob];ok("input."+r.label+".present",typeof b==="string");if(typeof b==="string")eq("input."+r.label+".whole_identity",H.ident(b),r.identity);}
 const source=textOf("SOURCE"),pub=textOf("PUBLIC"),full=textOf("FULL"),parentSource=textOf("PARENT_SOURCE"),parentFull=textOf("PARENT_FULL");
 const api=jsonOf("API"),pa=jsonOf("PARENT_API"),g=jsonOf("GENERATOR"),inv=jsonOf("INVERSE"),arg=jsonOf("ARGUMENT"),pd=jsonOf("PARENT_PEER_DECISION"),pr=jsonOf("PARENT_PEER_REPORT");
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 eq("api.fresh_count",api.declarations.length,7);
 for(const d of api.declarations){const fresh=P.apiDecl(source,d.name,api.source.git_blob,d.kind);for(const f of fields)eq("fresh."+d.name+"."+f,fresh[f],d[f]);eq("fresh."+d.name+".fields",Object.keys(d).sort(),fields.slice().sort());}
 const inherited=[...pa.declarations,...pa.used_contracts];eq("api.inherited_count",api.used_contracts.length,52);
 inherited.forEach((d,i)=>eq("inherited.literal_complete_contract."+i,api.used_contracts[i],d));
 eq("api.owner_count",new Set([...api.declarations,...api.used_contracts].map(d=>d.owner)).size,20);
 for(const [key,label]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["generator","GENERATOR"]])eq("api.identity."+key,api[key],H.ident(textOf(label)));
 eq("api.direct_import.module",api.direct_import.module,"P196."+pa.module);
 eq("api.direct_import.source",api.direct_import.source,H.ident(parentSource));
 eq("api.parent.endpoint",api.parent.endpoint,pa.declarations.at(-1));
 eq("parent.peer.source",pd.candidate.source,H.ident(parentSource));eq("parent.peer.api",pd.candidate.api,H.ident(textOf("PARENT_API")));eq("parent.peer.full",pd.candidate.full,H.ident(parentFull));
 eq("parent.peer.report",pd.independent.report,H.ident(textOf("PARENT_PEER_REPORT")));
 eq("parent.peer.checks",[pr.passed,pr.total,pr.failures.length],[2240,2240,0]);
 eq("parent.peer.contracts",pr.counts.total_contracts,52);
 eq("parent.peer.findings",pd.findings,[]);
 eq("parent.peer.status",pd.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const endpoint=api.declarations.at(-1),local=api.declarations.at(-2),parentEndpoint=pa.declarations.at(-1);
 eq("original20.binders",endpoint.binders,parentEndpoint.binders);eq("original20.args",endpoint.args,pa.original20_parent?.args||parentEndpoint.args);
 eq("original20.api",api.original20,endpoint.args);eq("local19.api",api.local19,local.args);
 eq("original20.arity",endpoint.arity,20);eq("local19.arity",local.arity,19);
 ok("original20.whole_parent_first",endpoint.type.startsWith("("+parentEndpoint.type+") ∧\n"));
 ok("original20.whole_parent_call_first",endpoint.body.startsWith("by\n  have retained := earlier_q_one_backward_seventeen_one_three_excluded\n    L W P a r u v q h p g k n system before inside qOne qEight flat actual\n  refine ⟨retained, ?_⟩"));
 for(const needle of ["have physical := retained.1.1.2 earlierOne","have base := retained.1.1.1.1","have lower : 7 ≤ 4 + n := base.1.2.1","have atE := before (n - 2) eInside","have atT := before (n - 3) tInside","system lower actual.2.1 physical atE atT qTwelve"])ok("original20.actual_supplier."+needle,endpoint.body.includes(needle));
 for(const n of ["Cell","actual_ng_cell","actual_growing_eq"]){const a=api.declarations.find(d=>d.name===n),b=pa.declarations.find(d=>d.name===n),r=inv.private_copies.find(d=>d.name===n);eq("private.literal."+n,a.declaration,b.declaration);eq("private.inverse."+n,[r.parent_owner,r.parent_offset,r.source_offset,r.declaration,r.literal],[b.owner,b.offset,a.offset,a.declaration,true]);}
 const patch=(s,spans)=>{let out=s;for(const r of spans.slice().sort((a,b)=>b.offset-a.offset)){if(out.slice(r.offset,r.offset+r.before.length)!==r.before)throw Error("patch mismatch");out=out.slice(0,r.offset)+r.after+out.slice(r.offset+r.before.length);}return out;};
 eq("inverse.header.spans",inv.endpoint_header_adapter.spans.length,2);
 eq("inverse.header.before",H.ident(parentEndpoint.header),inv.endpoint_header_adapter.before);eq("inverse.header.after",H.ident(endpoint.header),inv.endpoint_header_adapter.after);
 eq("inverse.header.forward",patch(parentEndpoint.header,inv.endpoint_header_adapter.spans),endpoint.header);
 eq("inverse.header.reverse",patch(endpoint.header,inv.endpoint_header_adapter.reverse_spans),parentEndpoint.header);
 const publicDecls=api.declarations.filter(d=>!d.header.startsWith("private ")),publicBlocks=P.assertionBlocks(pub);
 eq("public.block_count",publicBlocks.length,4);
 for(let i=0;i<publicDecls.length;i++){const d=publicDecls[i],expected=P.publicExample(d);eq("public.complete_assertion."+d.name,publicBlocks[i],expected);eq("public.generator_example."+d.name,g.public_examples[i],{qualified:d.qualified,text:expected});}
 eq("public.generator_bytes",g.public_prefix+g.public_examples.map(e=>e.text).join("\n\n")+"\n\n"+g.public_suffix_queries.join("\n")+"\n",pub);
 eq("public.axiom_queries",g.public_suffix_queries,publicDecls.map(d=>"#print axioms "+d.qualified));
 eq("full.literal_parent_adapter",g.full_prefix+parentFull+g.full_suffix,full);
 eq("full.inverse.prefix",inv.full_audit.prefix,g.full_prefix);eq("full.inverse.suffix",inv.full_audit.suffix,g.full_suffix);
 eq("full.inverse.parent",full.slice(g.full_prefix.length,full.length-g.full_suffix.length),parentFull);
 eq("full.appended_public_without_import",g.full_suffix,"\n"+pub.slice(pub.indexOf("\n")+1));
 const pbs=P.assertionBlocks(parentFull),fbs=P.assertionBlocks(full);
 eq("full.inherited_assertions_literal",fbs.slice(0,pbs.length),pbs);eq("full.new_assertions_literal",fbs.slice(pbs.length),publicBlocks);
 const counts=s=>{const blocks=P.assertionBlocks(s);let args=0,terminal=0,recursive=0,constructor=0;for(const b of blocks){const rest=b.replace(/^example\s*/,""),ix=P.topColon(rest);args+=P.binderArgs(rest.slice(0,ix).trim()).length;if(/exact (?:Iff\.)?rfl$/.test(b.trim()))terminal++;else if(/cases[^\n]*<;>\s*rfl$/.test(b.trim()))recursive++;else if(/\n\s*constructor\n/.test(b))constructor++;}return {triple:[blocks.length,args,terminal+recursive+constructor],body:{terminal,recursive,constructor}};};
 const pc=counts(pub),fc=counts(full);eq("public.counts",pc.triple,[4,54,2]);eq("full.counts",fc.triple,[484,5045,272]);eq("full.body_breakdown",fc.body,{terminal:266,recursive:5,constructor:1});eq("api.counts.public",api.counts.public,pc.triple);eq("api.counts.full",api.counts.full,fc.triple);
 const imports=s=>{let active=true,leading=0,late=0;for(const l of P.scanLean(s).split("\n")){if(!l.trim())continue;if(/^import\s/.test(l)){if(active)leading++;else late++;}else active=false;}return [leading,late];};
 for(const[label,s,leading]of[["source",source,1],["public",pub,1],["full",full,79]]){eq(label+".import_header",imports(s),[leading,0]);ok(label+".autoImplicit",P.scanLean(s).includes("set_option autoImplicit false"));ok(label+".async",P.scanLean(s).includes("set_option Elab.async false"));ok(label+".no_admission_or_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.scanLean(s)));}
 const queries=s=>[...P.scanLean(s).matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("full.queries_literal",queries(full),[...queries(parentFull),...publicDecls.map(d=>d.qualified)]);
 eq("full.query_count",queries(full).length,484);eq("full.queries_unique",new Set(queries(full)).size,484);
 eq("argument.source",arg.source,H.ident(source));eq("argument.parent_peer",arg.parent_peer,H.ident(textOf("PARENT_PEER_DECISION")));
 eq("argument.topic_count",arg.topics.length,24);eq("argument.declared_topic_count",arg.topic_count,24);
 for(const t of arg.topics){const d=api.declarations.find(d=>d.name===t.declaration);ok("argument.declaration."+t.topic,!!d);eq("argument.offset."+t.topic,source.slice(t.source_offset_utf16,t.source_offset_utf16+t.needle.length),t.needle);ok("argument.anchor_inside_declaration."+t.topic,!!d&&t.source_offset_utf16>=d.offset&&t.source_offset_utf16+t.needle.length<=d.offset+d.declaration.length);}
 eq("argument.original20",arg.original20,endpoint.args);eq("argument.local19",arg.local19,local.args);
 eq("source.new_declarations",Array.from(P.scanLean(source).matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm),m=>m[1]),api.declarations.map(d=>d.name));
 eq("execution.zero",api.execution,{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0});
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-seventeen-one-twelve-bands-author-report-v1",status:failures.length?"FAIL_SOURCE_DATA_CHECKS":"PASS_SOURCE_DATA_CHECKS_UNCOMPILED",source:api.source,total:checks.length,passed:checks.length-failures.length,failures,counts:{fresh_contracts:7,closed_inherited_contracts:52,total_contracts:59,owners:20,inputs:inputs.entries.length,public:pc.triple,full:fc.triple,body:fc.body,argument_topics:24},checks,qualification:"Identity, full-source/API/scope/audit/inverse and source-argument-anchor checks only. Parent peer2240 reused, not rerun. Ordinary Lean source proof awaits compilation and emitted-axiom verification; anchors are not automatic mathematical proof.",execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
})
