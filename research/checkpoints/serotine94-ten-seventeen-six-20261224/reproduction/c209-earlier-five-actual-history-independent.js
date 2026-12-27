function reviewEarlierFiveActual(c,parent,oldActual,clockSource,parser,u){
 const checks=[],ck=(name,pass)=>{if(!pass)throw Error(name);checks.push({name,pass:true});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=(s,p)=>u.git(s)===p.blob&&u.bytes(s)===p.bytes&&u.sha256(s)===p.sha256;
 const source=c.source.complete_text,audit=c.audit.complete_text;
 ck("source full identity",id(source,c.source.pin));ck("audit full identity",id(audit,c.audit.pin));
 const ns="Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory",qualified=ns+".ActualNineNineElevenEarlierFiveHistory";
 ck("unique qualified result in audit",audit.split(qualified).length===2);
 const normalizedAudit=audit.replace(qualified,"ActualNineNineElevenEarlierFiveHistory");
 const ep=parser(c.module,source,normalizedAudit);
 ck("full6 unchanged caller",ep.length===1&&ep[0].explicit_inputs===6&&same(ep[0].ordered_inputs,["k","d","L","hcan","prefixData","fourth"]));
 ck("full public header",ep[0].complete_source_header===c.public_interface.complete_header);
 ck("complete result definition",source.includes(c.complete_result_definition));
 ck("source strict options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 ck("audit strict options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
 ck("no proof escape",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,""))));
 const ctx=c.complete_source_context,by=new Map(ctx.map(x=>[x.module,x]));
 ck("all20 full context identities",ctx.length===20&&ctx.every(x=>id(x.complete_text,x.pin)));
 const edges=[],external=[];
 for(const x of ctx){const imports=[...x.complete_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);if(!same(imports,x.direct_imports))throw Error("imports "+x.module);for(const dep of imports)(by.has(dep)?edges:external).push({module:x.module,imports:dep});}
 ck("literal project graph31",edges.length===31&&same(edges,c.literal_import_graph.edges));
 ck("only external Std",external.length===1&&external[0].imports==="Std");
 for(const p of c.called_public_interfaces){const q=ctx.find(x=>x.pin.blob===p.source.blob);ck("accepted or reviewed API "+p.qualified,!!q&&q.complete_text.includes(p.complete_header));}
 for(const r of c.literal_reuse){const old=r.source.blob===c.width_pattern.source.blob?clockSource:oldActual;ck("literal reuse "+r.role,id(r.complete_text,r.identity)&&source.includes(r.complete_text)&&old.includes(r.complete_text));}
 function appendCheck(doc,raw){let out="";for(const op of doc.operations){if(op.kind!=="append"||op.offset!==out.length)throw Error("append preimage");out+=op.text;}if(out!==raw)throw Error("forward");for(const op of doc.operations.slice().reverse()){if(out.slice(op.offset)!==op.text)throw Error("inverse");out=out.slice(0,op.offset);}return out==="";}
 ck("source5 exact forward inverse",c.complete_construction.source_create_from_empty.operations.length===5&&appendCheck(c.complete_construction.source_create_from_empty,source));
 ck("audit1 exact forward inverse",c.complete_construction.audit_create_from_empty.operations.length===1&&appendCheck(c.complete_construction.audit_create_from_empty,audit));
 function transform(rows,ops,reverse){let out=JSON.parse(JSON.stringify(rows));for(const op of reverse?ops.slice().reverse():ops){if(op.kind==="replace"){const a=reverse?op.after:op.before,b=reverse?op.before:op.after;if(!same(out[op.index],a))throw Error("replace preimage");out[op.index]=b;}else if((op.kind==="insert")!==reverse){out.splice(op.index,0,reverse?op.before:op.after);}else{const a=reverse?op.after:op.before;if(!same(out[op.index],a))throw Error("remove preimage");out.splice(op.index,1);}}return out;}
 const ops=c.context_only_rebase.operations;ck("context6 exact forward",ops.length===6&&same(transform(parent.complete_source_context,ops,false),ctx));ck("context6 exact inverse",same(transform(ctx,ops,true),parent.complete_source_context));
 ck("selected accepted-bound composition",ctx.some(x=>x.pin.blob==="90c38d3b408cbd4c364dbdf4c77f455346af0cd3")&&!ctx.some(x=>x.module.endsWith("TwoFourSeventeenFourthBound")));
 ck("EarlierFive parent literal",by.get("P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth").complete_text===parent.source.complete_text);
 ck("native remains pending",c.native.status==="NOT_RUN");
 return {checks,check_count:checks.length,all_checks_pass:true,public_interface:ep[0],audit_comparison:{method:"Normalize the single fully qualified result-definition reference for type comparison only.",actual_audit:audit,source_unchanged:true,audit_unchanged:true},context_identities:ctx.map(x=>({module:x.module,pin:x.pin})),findings:[]};
}