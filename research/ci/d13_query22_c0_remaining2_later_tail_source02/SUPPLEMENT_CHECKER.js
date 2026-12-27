function verifyRemaining2Supplement(W,old,reg,ctx,group,originalState,recoveryState){
 const c=W.caller,rows=[],pins=[];
 const ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function publicPin(p,where){
  ck("public object "+where,!!p&&typeof p==="object"&&!Array.isArray(p));
  if(!p||typeof p!=="object")return;
  ck("public path "+where,typeof p.path==="string"&&p.path.length>0&&!p.path.startsWith("/")&&!p.path.split("/").includes(".."));
  ck("public digest "+where,/^[a-f0-9]{64}$/.test(p.sha256||""));
  ck("public size "+where,Number.isInteger(p.bytes)&&p.bytes>=0&&p.bytes<=33554432);
  ck("exact executable dictionary "+where,eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));
  ck("exact executable tree pin "+where,!!reg[p.path]&&reg[p.path].sha256===p.sha256&&reg[p.path].bytes===p.bytes&&(!p.blob||reg[p.path].blob===p.blob));
  pins.push({where,path:p.path,sha256:p.sha256,bytes:p.bytes,blob:p.blob||reg[p.path]?.blob});
 }
 const wt=W.files[W.controls.wrapper.path].text;
 for(const m of wt.matchAll(/public\(c\['([^']+)'\]\)/g))publicPin(c[m[1]],"caller/"+m[1]);
 for(let i=0;i<c.accepted_after322_groups.length;i++){
  const g=c.accepted_after322_groups[i];
  for(const[k,p]of Object.entries(g.records))publicPin(p,"groups/"+i+"/records/"+k);
  for(let j=0;j<(g.evidence||[]).length;j++)publicPin(g.evidence[j],"groups/"+i+"/evidence/"+j);
  for(const m of g.modules)for(const k of["source","encoded_object"])publicPin(g.pairs[m][k],"groups/"+i+"/pairs/"+m+"/"+k);
 }
 publicPin(c.local_original_scalar_copy.helper,"local/helper");
 publicPin(c.local_original_scalar_copy.plan,"local/plan");
 for(const m of c.target_order){const t=c.targets[m];publicPin({path:t.public_source_path,sha256:t.source_sha256,bytes:t.source_bytes,blob:t.source_blob},"targets/"+m+"/source");publicPin(t.audit,"targets/"+m+"/audit");}
 const rp=W.config.report_prefix;
 ck("canonical current report prefix",/^reports\/research\/[a-z0-9-]+\/$/.test(rp));
 ck("report exact prefix literal",W.files[W.controls.report.path].text.includes("relative = '"+rp+"' + key"));
 ck("publisher exact prefix literal",W.files[W.controls.publisher.path].text.includes("prefix = '"+rp+"'"));
 ck("report lane key",W.files[W.controls.report.path].text.includes("os.environ['GITHUB_RUN_ID'] + '_' + os.environ['GITHUB_RUN_ATTEMPT'] + '_' + lane"));
 ck("publisher lane key",W.files[W.controls.publisher.path].text.includes("relative = prefix + key + '_' + lane"));
 ck("publication helper unchanged",eq(c.publication_helper,old.publication_helper));
 ck("two targets only",c.target_order.length===2&&c.target_order.every(m=>!Object.hasOwn(c.modules,m)));
 ck("all5 completed copy-only",group.modules.every(m=>Object.hasOwn(c.modules,m)&&!Object.hasOwn(c.targets,m)));
 ck("full context original exact",eq(c.modules,ctx.modules));
 ck("original state closed",originalState.closed===true);
 ck("recovery state closed",recoveryState.closed===true);
 ck("full old caller pins unchanged",Object.entries(old.public_files).every(([p,v])=>eq(c.public_files[p],v)));
 ck("full old qualified local records unchanged",c.local_original_scalar_copy.module_order.every(m=>eq(c.modules[m],old.modules[m])));
 return{schema:"p196.remaining2.executable-pin-and-report-supplement.v1",status:rows.every(r=>r.pass)?"PASS":"BLOCKED",checks:rows.length,executable_dictionary_count:pins.length,failures:rows.filter(r=>!r.pass),rows,expanded_public_pins:pins,metadata_only:true,control_body_invocations:0,original_calls:0,qualification:"Source-derived expansion of each current wrapper public call, group records/evidence/pairs, local plan/helper and current target source/audit dictionaries. No carriers were fetched or decoded. The prior complete validator remains byte-exact."};
}
