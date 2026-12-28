function reconstructBuilderReceipt(batchRecord,standalone,module){
 const field=(n,k)=>{if(n?.kind!=="object")throw Error("Object token required");const x=n.entries.find(e=>e.key.value===k);if(!x)throw Error("Missing "+k);return x.node;};
 const candidates=field(batchRecord.node,"completed_targets").items;
 const active=field(batchRecord.node,"active_target");
 const all=[...candidates,...(active.kind==="object"?[active]:[])];
 const target=all.find(n=>field(n,"module").value===module);if(!target)throw Error("Target absent");
 const br=field(target,"original_builder_result");
 const rootOrder=["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256","steps","passed","source_unchanged","olean_sha256","axioms","axiom_audit_passed"];
 const stepOrder=["name","command","exit_code","seconds","maxrss_kib","log","log_sha256"];
 const reorder=(n,order)=>{const keys=n.entries.map(e=>e.key.value);if(keys.some(k=>!order.includes(k)))throw Error("Unexpected writer field");return{...n,entries:order.filter(k=>keys.includes(k)).map(k=>n.entries.find(e=>e.key.value===k))};};
 const ordered=reorder(br,rootOrder);
 ordered.entries=ordered.entries.map(e=>{if(e.key.value==="steps")return{...e,node:{...e.node,items:e.node.items.map(n=>reorder(n,stepOrder))}};if(e.key.value==="axioms"){const original=standalone.find(r=>r.data.module===module&&r.data.passed===true);if(!original)throw Error("Original audit order absent");return{...e,node:field(original.node,"axioms")};}return e;});
 function format(n,level){if(n.kind==="string"||n.kind==="scalar")return n.raw;if(n.kind==="array")return n.items.length?"[\n"+n.items.map(v=>" ".repeat((level+1)*2)+format(v,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"]":"[]";if(n.kind==="object")return n.entries.length?"{\n"+n.entries.map(e=>" ".repeat((level+1)*2)+e.key.raw+": "+format(e.node,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"}":"{}";throw Error("Token kind");}
 return format(ordered,0)+"\n";
}