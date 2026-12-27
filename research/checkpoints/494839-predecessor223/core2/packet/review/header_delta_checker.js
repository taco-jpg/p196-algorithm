function checkCoreHeaderAndDelta(api,inverse,contract){
 const checks=[],failures=[];const add=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);if(!pass)failures.push(r);};
 function assignments(t){const ms=[...t.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,ms[i+1]?.index??t.length)]));}
 const old=assignments(api.header.baseline_complete_source),cur=assignments(api.header.complete_source);
 const changes=new Set(["BRANCH","WORKFLOW","GATE","SUBJECTS","EXPECTED_ORIGINAL_ROWS"]);
 for(const name of Object.keys(old))add("header."+name+".exact_scope",changes.has(name)?cur[name]!==old[name]:cur[name]===old[name]);
 const extras=["CORE97_ADDITIONAL_ORIGINALS_API","CORE97_ADDITIONAL_METADATA_BINDINGS","CORE97_ADDITIONAL_MODULES","CORE97_ADDITIONAL_ROWS","CORE97_ADDITIONAL_BATCHES","CORE97_CURRENT_RECENT_SELECTION"];
 add("header.exact_additions",JSON.stringify(Object.keys(cur).filter(k=>!(k in old)))===JSON.stringify(extras));
 for(const [name,field]of [["BRANCH","branch"],["WORKFLOW","workflow"],["GATE","owned_prefix"]])add("header.route."+name,cur[name].trim()===name+" = "+JSON.stringify(contract[field]));
 const foundation=inverse.operations.find(o=>o.label==="complete restore_foundation");
 add("foundation.sole_two_counts",foundation.before.replace('inventory["selected_object_files"] == 23','inventory["selected_object_files"] == 37').replace('progress.update(status="EXACT_23_ORIGINALS_RESTORED", selected_objects=23)','progress.update(status="EXACT_37_ORIGINALS_RESTORED", selected_objects=37)')===foundation.after);
 const emit=inverse.operations.find(o=>o.label==="complete emit_retained_text");
 add("retention.sole_protocol",emit.before.replaceAll("p196-fresh18-eleven-retained-text-parts-v1","p196-remaining97-core-two-retained-text-parts-v1").replaceAll("P196_FRESH18_ELEVEN_RETAINED_","P196_REMAINING97_CORE_TWO_RETAINED_")===emit.after);
 const main=inverse.operations.find(o=>o.label==="complete main"),b=main.before.split("\n"),a=main.after.split("\n");
 add("main.same_line_count",a.length===b.length);
 const expected=[3,6,7,8,24,25,82,143,151,162,239,243,259];
 const diffs=a.map((x,i)=>x===b[i]?null:i+1).filter(x=>x!==null);
 add("main.thirteen_changed_lines",JSON.stringify(diffs)===JSON.stringify(expected),diffs);
 const required=[
 ['"official_subjects": 2',8],
 ['authenticate_core97_originals(manifest, gate, output)',82],
 ['"exact 45 restored import files"',143],
 ['result["restored_original_count"] = 45',151],
 ['if len(passed) == 2 else',239],
 ['if len(passed) == 2 else',243]
 ];
 for(const [text,line]of required)add("main.binding."+line,a[line-1].includes(text));
 add("main.checkpoint",a[24].includes(contract.source_checkpoint));
 return{schema:"p196-core97-independent-header-delta-comparison-v1",counts:{checks:checks.length,failures:failures.length},checks,failures};
}
