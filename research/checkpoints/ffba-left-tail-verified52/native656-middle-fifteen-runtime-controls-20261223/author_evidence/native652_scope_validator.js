function validateNative652Scope(ctx,H) {
 const checks=[];function check(label,ok,detail=null){checks.push({label,pass:!!ok,detail});}
 const old=ctx.oldPlan,targets=ctx.targets,core=ctx.core,closure=ctx.closure,counts=ctx.counts;
 const authority=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}])),selected=new Map(closure.pairs.map(r=>[r.module,r]));
 check("Current695 complete unique authority",core.accepted_count===695&&core.pairs.length===695&&authority.size===695);
 check("Current362 complete unique closure",closure.accepted_pairs===362&&closure.pairs.length===362&&selected.size===362);
 check("Two accepted modules removed only from executable list",targets.length===30&&old.targets.length===32&&targets.every((t,i)=>t.module===old.targets[i+2].module));
 for(let i=0;i<ctx.oldCore.pairs.length;i++)check("Old693 exact tuple "+(i+1),JSON.stringify(ctx.oldCore.pairs[i])===JSON.stringify(core.pairs[i]));
 check("Old693 complete prefix length",ctx.oldCore.pairs.length===693);
 for(const row of closure.pairs){const a=authority.get(row.module);check("Current accepted tuple "+row.ordinal,!!a&&a.ordinal===row.ordinal&&["imports","source_sha256","object_sha256"].every(k=>JSON.stringify(a[k])===JSON.stringify(row[k])));}
 const emitted=new Set();for(const row of closure.pairs){for(const d of row.imports)if(d.startsWith("P196."))check("Accepted import order "+row.module+" <- "+d,emitted.has(d));emitted.add(row.module);}
 const reachable=new Set(),prior=new Set();function visit(m){if(!m.startsWith("P196.")||reachable.has(m))return;const a=authority.get(m);check("Accepted dependency available "+m,!!a);if(!a)return;reachable.add(m);for(const d of a.imports)visit(d);}
 for(let i=0;i<targets.length;i++){const t=targets[i],p=old.targets[i+2],row=ctx.oldRows.find(r=>r.path===p.source_file);
  check("Target position "+t.module,t.position===i+1&&t.previous_native651_position===i+3);
  check("New target not accepted or repeated "+t.module,!authority.has(t.module)&&!prior.has(t.module));
  check("Target public audits literal "+t.module,JSON.stringify(t.expected_audits)===JSON.stringify(p.expected_audits));
  check("Target imports literal "+t.module,JSON.stringify(t.direct_imports)===JSON.stringify(p.direct_imports));
  check("Target body/options literal "+t.module,t.theorem_body_count===p.theorem_body_count&&t.autoImplicit_false===p.autoImplicit_false&&t.max_heartbeats===p.max_heartbeats);
  check("Actual predecessor source identity "+t.module,!!row&&row.bytes===p.source_bytes&&row.sha256===p.source_sha256&&row.git_blob===p.source_git_blob);
  if(i>0){const before={...p},after={...t};delete before.position;delete after.position;delete after.previous_native651_position;check("Other29 full records literal except order "+t.module,JSON.stringify(before)===JSON.stringify(after));}
  for(const d of t.direct_imports)if(d.startsWith("P196.")&&!prior.has(d))visit(d);
  prior.add(t.module);
 }
 check("Exact selected362 target dependency closure",reachable.size===362&&[...reachable].every(m=>selected.has(m)));
 for(const row of ctx.oldClosure.pairs)check("Old360 accepted input tuple retained "+row.module,!!selected.get(row.module)&&["ordinal","imports","source_sha256","object_sha256"].every(k=>JSON.stringify(row[k])===JSON.stringify(selected.get(row.module)[k])));
 for(let i=0;i<2;i++){const t=old.targets[i],a=authority.get(t.module);check("Reused accepted prefix source "+(694+i),a?.ordinal===694+i&&a.source_sha256===t.source_sha256&&selected.has(t.module));}
 const actual={targets:targets.length,theorem_bodies:targets.reduce((a,t)=>a+t.theorem_body_count,0),audits:targets.reduce((a,t)=>a+t.expected_audits.length,0),source_bytes:targets.reduce((a,t)=>a+t.source_bytes,0)};
 for(const k of Object.keys(actual))check("Exact scope "+k,actual[k]===counts[k],actual[k]);
 const d=ctx.repairDelta,oldText=ctx.oldSource,newText=ctx.newSource;
 check("Old first source exact",H.id(oldText).git_blob===old.targets[2].source_git_blob);
 check("Current first source exact",H.id(newText).git_blob===targets[0].source_git_blob&&H.id(newText).bytes===targets[0].source_bytes&&H.id(newText).sha256===targets[0].source_sha256);
 check("Complete declaration replacement forward",oldText.split(d.old_complete_declaration).length===2&&oldText.replace(d.old_complete_declaration,d.new_complete_declaration)===newText);
 check("Complete declaration replacement inverse",newText.split(d.new_complete_declaration).length===2&&newText.replace(d.new_complete_declaration,d.old_complete_declaration)===oldText);
 const audit=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const opts=s=>s.split("\n").filter(l=>/^set_option /.test(l));
 check("First source exact audit selector lines",JSON.stringify(audit(oldText))===JSON.stringify(audit(newText))&&audit(newText).length===5);
 check("First source exact imports",JSON.stringify(imports(newText))===JSON.stringify(targets[0].direct_imports));
 check("First source options literal",JSON.stringify(opts(oldText))===JSON.stringify(opts(newText)));
 check("Root50 accepted only two modules",ctx.intake.accepted_after===695&&ctx.intake.admitted_count===2&&ctx.intake.body_count===21&&ctx.intake.public_audit_count===15);
 return {schema:"p196-native652-static-scope-validation/v1",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,subject_executions:0,accepted_proof_replays:0};
}