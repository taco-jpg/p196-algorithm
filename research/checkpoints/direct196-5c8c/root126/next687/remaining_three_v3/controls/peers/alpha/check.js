return function check(I){
 const H=new Function(I.hash_integrity)(),R=JSON.parse(I.repair_record),checks=[];
 const add=(id,pass,details)=>checks.push({id,pass:!!pass,details});
 function declarations(s){const ms=[...s.matchAll(/^(?:theorem|def) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{let b=s.slice(m.index,ms[i+1]?.index??s.length);if(b.startsWith("theorem ")){b=b.slice(0,b.indexOf(":= by"));}else{b=b.split(/^#print|^end /m)[0];}return{name:m[1],body:b.trim()};});}
 const contracts={};
 for(const row of R.rows){const x=I.subjects[row.short],tag=row.short;
   for(const [key,pinKey] of [["original","original_source"],["selected","selected_source"],["audit","unchanged_audit"],["diff","diff"]]){
     add(tag+":"+key+":bytes",H.utf8(x[key]).length===row[pinKey].bytes,row[pinKey]);
     add(tag+":"+key+":sha",H.sha256(x[key])===row[pinKey].sha256,row[pinKey]);
   }
   add(tag+":forward",x.original.replace(/\bprefix\b/g,"sourcePrefix")===x.selected,"Whole source forward equality");
   add(tag+":inverse",x.selected.replace(/\bsourcePrefix\b/g,"prefix")===x.original,"Whole source inverse equality");
   add(tag+":old-count",(x.original.match(/\bprefix\b/g)||[]).length===row.replacements,row.replacements);
   add(tag+":new-count",(x.selected.match(/\bsourcePrefix\b/g)||[]).length===row.replacements,row.replacements);
   add(tag+":no-name-collision",!/\bsourcePrefix\b/.test(x.original),"The new identifier did not exist in the original.");
   add(tag+":no-old-token",!/\bprefix\b/.test(x.selected),"No bare reserved token remains.");
   add(tag+":byte-delta",H.utf8(x.selected).length-H.utf8(x.original).length===6*row.replacements,6*row.replacements);
   const oldC=declarations(x.original),newC=declarations(x.selected);
   contracts[tag]=newC;
   add(tag+":public-contracts",JSON.stringify(oldC)===JSON.stringify(newC),newC);
   add(tag+":exact-public-counts",newC.length===2&&newC.filter(z=>z.body.startsWith("def ")).length===1&&newC.filter(z=>z.body.startsWith("theorem ")).length===1,"One full theorem and one predicate");
   add(tag+":all-renames-in-proof",newC.every(z=>!/\b(?:prefix|sourcePrefix)\b/.test(z.body)),"No renamed token is in a public type or predicate.");
   add(tag+":imports",JSON.stringify(x.original.match(/^import .+$/gm))===JSON.stringify(x.selected.match(/^import .+$/gm)),x.selected.match(/^import .+$/gm));
   add(tag+":prints",JSON.stringify(x.original.match(/^#print axioms .+$/gm))===JSON.stringify(x.selected.match(/^#print axioms .+$/gm)),x.selected.match(/^#print axioms .+$/gm));
   add(tag+":audit-preserved",H.sha256(x.audit)===row.unchanged_audit.sha256,row.unchanged_audit);
   add(tag+":original-status",row.original_status===(tag==="selected"?"STRICT_BUILD_FAILED_IN_51536":"NOT_RUN"),row.original_status);
   add(tag+":no-admission",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(x.selected),"No admission or custom axiom introduced.");
 }
 for(const [name,x] of Object.entries(I.own_source_scan)){
   add("proactive:"+name+":pin",H.utf8(x.body).length===x.pin.bytes&&H.sha256(x.body)===x.pin.sha256,x.pin);
   add("proactive:"+name+":no-bare-prefix",!/\bprefix\b/.test(x.body),"Bounded scan of the four currently selected owned sources.");
 }
 add("no-accepted-generic-replay",R.accepted_generic_replay===false&&R.native_actions===0,"The accepted generic15915 is outside the repair target set.");
 const assessments=[
  {id:"alpha",finding:"Each change only renames a locally obtained hypothesis and all its uses. The new name is absent in the original, so no identifier capture or shadowing is introduced."},
  {id:"contracts",finding:"Each complete public theorem type and expanded predicate definition is literal. Whole imports, axiom prints and audit bytes are unchanged."},
  {id:"qualification",finding:"Only selected687 had the measured parser failure; high and saturated remain originally NOT_RUN. No failure or acceptance is imputed to them, and accepted generic15915 is not replayed."},
  {id:"proactive",finding:"The three frozen5659-chain sources and the newly selected15327 source contain no bare prefix token. This is a bounded text check, not a Lean execution or corpus-wide claim."}
 ];
 return{schema:"p196.next687.independent-binder-delta-peer.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DELTA_NATIVE_PENDING":"SOURCE_DELTA_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,assessments,contracts,source_pins:R.rows.map(r=>({module:r.module,original:r.original_source,selected:r.selected_source,audit:r.unchanged_audit})),candidate_author:"Root",reviewer:"issue_frontier",scope:"Narrow alpha-only source review; no whole mathematical peer or accepted supplier proof is repeated.",native_actions:0,lean_checker_actions:0,provider_replays:0,candidate_edits:0};
};