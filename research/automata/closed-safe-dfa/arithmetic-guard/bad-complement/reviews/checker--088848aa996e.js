function checkBadRepair(input,H){
 const {api,oldApi,closure,inverse,source,original,cache,batch,stdout}=input,checks=[];
 const check=(n,x)=>checks.push({name:n,pass:!!x});
 const pin=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const modules=new Map(closure.modules.map(x=>[x.module,x]));
 check("source pin",pin(H.textPin(source),api.source));
 check("source whole API",source===api.source_text);
 check("original whole text",original===inverse.before_text&&pin(H.textPin(original),inverse.before));
 check("repair whole inverse",source===inverse.after_text&&pin(H.textPin(source),inverse.after));
 let replay=original;
 for(const e of inverse.edits){check("unique exact edit "+e.id,replay.split(e.before).length===2);replay=replay.replace(e.before,e.after);}
 check("whole forward edit replay",replay===source);
 for(const e of inverse.edits.slice().reverse()){check("unique inverse edit "+e.id,replay.split(e.after).length===2);replay=replay.replace(e.after,e.before);}
 check("whole backward edit replay",replay===original);
 const changed=[];
 for(const d of api.own_declarations){const old=oldApi.own_declarations.find(x=>x.name===d.name);
  check("header retained "+d.name,d.header===old?.header&&d.full_type===old?.full_type&&d.visibility===old?.visibility);
  check("own full source slice "+d.name,source.slice(d.source_start_utf16,d.source_end_utf16)===d.complete_declaration);
  if(d.complete_declaration!==old.complete_declaration)changed.push(d.local_name);
 }
 check("only three measured bodies changed",eq(changed.sort(),["eleven_accepts","noBadDFA_accepts","foldPrefix_head"].sort()));
 check("25 declarations retained",api.own_declarations.length===25&&oldApi.own_declarations.length===25);
 check("4 public full types retained",eq(api.public_declarations.map(x=>({name:x.name,type:x.full_type})),oldApi.public_declarations.map(x=>({name:x.name,type:x.full_type}))));
 check("3 source audits retained",eq(api.ordered_audits,oldApi.ordered_audits)&&api.ordered_audits.length===3);
 check("driver bytes retained",eq(api.driver,oldApi.driver)&&pin(H.textPin(api.driver.source_text),api.driver.source));
 const actual=[...cache.restored_rows,...cache.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
 for(const m of closure.modules){check("whole source "+m.module,pin(H.textPin(m.source_text),m.source));if(m.module!==api.module){const p=actual.find(x=>x.module===m.module),c=closure.current_providers.find(x=>x.module===m.module);check("exact native source "+m.module,pin(p?.source,m.source));check("exact native object "+m.module,pin(p?.object,c?.object));}}
 check("nine-module eight-provider cone",closure.modules.length===9&&closure.current_providers.length===8);
 for(const d of api.direct_contracts){const m=modules.get(d.module),old=oldApi.direct_contracts.find(x=>x.name===d.name);check("direct full source slice "+d.name,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.complete_declaration);check("direct header/body retained "+d.name,d.header===old?.header&&d.complete_declaration===old?.complete_declaration&&pin(d.source,old?.source));}
 check("18 exact contracts",api.direct_contracts.length===18);
 const bad=batch.results.find(x=>x.module===api.module);
 check("original source rejected",bad?.status==="REJECTED"&&bad.original.exit_code===1&&bad.original.adoptable_object===false&&pin(bad.source,inverse.before));
 check("actual three errors preserved",(stdout.match(/: error:/g)||[]).length===3&&pin(H.textPin(stdout),inverse.measured_stdout));
 check("dependent sources remain uninvoked",batch.uninvoked.length===2&&batch.uninvoked.every(x=>x.compiler_invocations===0));
 check("no source axiom/hole",!/\b(sorry|admit|axiom|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 return {schema:"P196_ROOT494839_CURRENT_BAD_REPAIR_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_replay:0};
}
