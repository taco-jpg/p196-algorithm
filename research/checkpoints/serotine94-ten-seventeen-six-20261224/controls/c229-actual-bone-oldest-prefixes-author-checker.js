function verifyActualBOnePrefixes(s,p,d,H) {
 const out=[];const n=s.new_module,c=n.components,v=s.conservation.complete_record;
 function q(name,x){out.push({name,pass:Boolean(x)});}
 function id(t,pin){return H.git(t)===pin.blob&&H.bytes(t)===pin.bytes&&H.sha256(t)===pin.sha256;}
 function norm(t){return t.replace(/\s+/g," ").trim();}
 function binders(h){const t=h.replace(/^(?:theorem\s+\S+|example)/,""),r=[];let i=0;while(i<t.length){if(t[i]===":")break;if(t[i]!=="("){i++;continue;}let depth=1,j=i+1;for(;j<t.length&&depth;j++){if(t[j]==="(")depth++;if(t[j]===")")depth--;}if(depth)throw Error("binder");const b=t.slice(i+1,j-1);r.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return r;}
 q("new complete source identity",id(n.complete_source,n.source));q("new complete audit identity",id(n.complete_audit,n.audit));
 q("one public theorem and one definition",(n.complete_source.match(/^theorem /gm)||[]).length===1&&(n.complete_source.match(/^def /gm)||[]).length===1);
 q("no private scalar reproof",(n.complete_source.match(/^private theorem /gm)||[]).length===0&&!/\bomega\b/.test(c.proof));
 q("six original caller inputs",JSON.stringify(binders(c.header))===JSON.stringify(["k","d","L","hcan","prefixData","fourth"]));
 q("original caller type preserved",c.header.replace(c.thm,p.new_module.components.thm).replace(c.defName,p.new_module.components.defName)===p.new_module.components.header);
 const e=n.complete_audit.slice(n.complete_audit.indexOf("example"),n.complete_audit.indexOf(" :=",n.complete_audit.indexOf("example")));
 q("full audit type matches",norm(e)===norm(c.header.replace("theorem "+c.thm,"example")));
 q("full6 audit application",n.complete_audit.includes(c.thm+"\n    k d L hcan prefixData fourth"));
 q("qualified axiom query",n.complete_audit.includes("#print axioms Direct196Nongrowth."+c.module+"."+c.thm));
 q("one audit example/query",(n.complete_audit.match(/^example/gm)||[]).length===1&&(n.complete_audit.match(/^#print axioms /gm)||[]).length===1);
 q("options literal",JSON.stringify(n.complete_source.match(/^set_option.*$/gm))===JSON.stringify(p.new_module.complete_source.match(/^set_option.*$/gm)));
 q("no trust/resource changes",!/\b(sorry|admit|native_decide)\b|^axiom |^set_option (?:maxHeartbeats|maxRecDepth)/m.test(n.complete_source));
 let f=p.new_module.complete_source;for(const x of v.source.operations){if(f.split(x.old).length!==2)throw Error("source span");f=f.replace(x.old,x.new);}
 q("eight source changes exact",v.source.operations.length===8&&f===n.complete_source);
 for(const x of [...v.source.operations].reverse())f=f.replace(x.new,x.old);
 q("whole source inverse",f===p.new_module.complete_source);
 let o=p.new_module.complete_source,z=n.complete_source;for(const x of v.source.operations){o=o.replace(x.old,"");z=z.replace(x.new,"");}
 q("literal source outside bytes",o===z&&H.bytes(o)===v.source.outside.bytes&&H.sha256(o)===v.source.outside.sha256);
 let pr=p.new_module.components.selectedDef;for(const x of v.predicate.operations)pr=x.old===""?pr.slice(0,x.at)+x.new+pr.slice(x.at):pr.replace(x.old,x.new);
 q("three predicate changes exact",v.predicate.operations.length===3&&pr===c.selectedDef);
 for(const x of [...v.predicate.operations].reverse())pr=x.old===""?pr.slice(0,x.at)+pr.slice(x.at+x.new.length):pr.replace(x.new,x.old);
 q("whole predicate inverse",pr===p.new_module.components.selectedDef);
 let au=p.new_module.complete_audit;for(const x of v.audit.operations){if(au.split(x.old).length-1!==x.count)throw Error("audit count");au=au.split(x.old).join(x.new);}
 q("three audit substitutions exact",v.audit.operations.length===3&&au===n.complete_audit);
 for(const x of [...v.audit.operations].reverse())au=au.split(x.new).join(x.old);
 q("whole audit inverse",au===p.new_module.complete_audit);
 q("80 original entries retained",c.oldEntries.length===80&&c.entries.length===81&&JSON.stringify(c.entries.slice(0,80))===JSON.stringify(c.oldEntries));
 const ret=c.proof.slice(c.proof.lastIndexOf("exact ⟨")+7).split("⟩")[0].split(",").map(x=>x.trim());
 q("81-entry final constructor",JSON.stringify(ret)===JSON.stringify(c.entries));
 const take=c.proof.match(/obtain ⟨([\s\S]*?)⟩ := parent\.2/);
 q("same complete parent tail selected",take&&JSON.stringify(take[1].split(",").map(x=>x.trim()))===JSON.stringify(c.oldEntries.slice(1)));
 q("whole actual parent retained",c.selectedDef.includes("  "+p.new_module.components.defName+" k d L ∧"));
 q("no new witnesses or maps",!/\b(canonical_exists|previous_columns|physical_step_of_orbit)\b/.test(c.proof));
 q("only existing B1 conclusion guard",c.guard.startsWith("carry (columnSum v LV) (LV - 2) = 1 →")&&!c.header.includes("highTwo"));
 q("same B1 record copied",c.proof.includes("have bOneKeep := bOne highTwoOne"));
 q("fifth B1 field supplies same b prefix",c.proof.includes("⟨_seven, _frontier, _aHighOne, _bNoOverflow, prefixB,\n      _cOverflow⟩ := bOneKeep"));
 q("retained unconditional same c growth supplied",c.proof.includes("LC LB haC cb prefixB oldestGrows"));
 q("complete generic record appended",c.guard.includes("GrowingSevenEightEightData\n            (columnSum c LC) (columnSum b LB) LC LB"));
 for(const api of s.complete_called_public_interfaces){
 q("complete ordered call: "+api.role,c.proof.split(api.selected_application).length===2&&binders(api.complete_source_header).length===api.explicit_inputs);
 const r=s.complete_source_context.find(x=>x.module===api.module);
 q("called source/header identity: "+api.role,r&&r.pin.blob===api.source.blob&&r.complete_text.includes(api.complete_source_header));
 q("called audit identity: "+api.role,id(api.complete_audit,api.audit));
 }
 const ctx=s.complete_source_context,imports=t=>[...t.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 q("89 complete parent records literal",ctx.length===91&&JSON.stringify(ctx.slice(0,89))===JSON.stringify(p.complete_source_context));
 q("all context source identities",ctx.every(x=>id(x.complete_text,x.pin)));
 q("all direct imports exact",ctx.every(x=>JSON.stringify(imports(x.complete_text))===JSON.stringify(x.direct_imports)));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(y=>y!=="Std").map(y=>[x.module,y]));
 q("151 exact edges",edges.length===151&&JSON.stringify(edges)===JSON.stringify(s.literal_import_graph));
 q("147 old edges literal",JSON.stringify(edges.slice(0,147))===JSON.stringify(p.literal_import_graph));
 const by=new Map(ctx.map(x=>[x.module,x])),seen=new Set(),active=new Set();let cyc=false;
 function walk(name){if(name==="Std"||seen.has(name))return;if(active.has(name)){cyc=true;return;}active.add(name);if(!by.has(name))throw Error("missing import");for(const x of by.get(name).direct_imports)walk(x);active.delete(name);seen.add(name);}walk(n.module);
 q("91-node acyclic reachable graph",by.size===91&&seen.size===91&&!cyc);
 q("complete donor context source match",d.complete_source_context.every(x=>{const r=by.get(x.module);return r&&r.complete_text===x.complete_text&&r.pin.blob===x.pin.blob;}));
 const audits=ctx.filter(x=>typeof x.audit?.complete_text==="string");
 q("51 complete embedded audit identities",audits.length===51&&audits.every(x=>id(x.audit.complete_text,x.audit.pin||x.audit)));
 q("historical audit representation retained",ctx.filter(x=>x.audit&&!x.audit.complete_text).length===4&&ctx.filter(x=>!x.audit).length===36);
 q("source/audit exact readbacks",s.artifact_readbacks.every(x=>x.created&&x.readback_verified));
 q("source-only native/peer boundary",s.native.status==="NOT_RUN"&&s.independent_review.status==="PENDING");
 return {checks:out,check_count:out.length,all_pass:out.every(x=>x.pass)};
}
