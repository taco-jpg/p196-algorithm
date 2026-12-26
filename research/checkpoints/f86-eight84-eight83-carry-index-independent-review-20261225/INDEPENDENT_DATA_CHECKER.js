"use strict";
/*
Independent DATA-only review of 6569f3cc: four carry-index goal normalizations.
No Lean, parser elaborator, author checker, project helper, model, network,
filesystem, process or reference operation is performed by this function.
*/
function verifyEight84Eight83Repair(input, helpers) {
  const {files:f,authorityBodies:a,git:g,changeAPI}=input;
  const {fingerprint:fp,utf8,sha1bytes}=helpers;
  const checks=[];
  function ck(id,passed,detail) { checks.push({id,passed:passed===true,...(detail===undefined?{}:{detail})}); }
  function canon(v) { if(Array.isArray(v))return v.map(canon); if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v; }
  const eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
  const count=(s,t)=>s.split(t).length-1;
  const json=n=>JSON.parse(f[n]);
  const aj=n=>JSON.parse(a[n]);
  function bind(id,body,want) { const got=fp(body); for(const k of ["bytes","sha256","git_blob_sha1"])ck(id+" "+k,got[k]===want[k],{actual:got[k],expected:want[k]}); return got; }
  function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
  function declarations(s) {
    return [...s.matchAll(/^(?:private\s+)?(?:theorem|lemma)\s+([^\s(]+)/gm)].map(m=>{
      const e=s.indexOf(":=",m.index);
      if(e<0)throw new Error("missing declaration assignment: "+m[1]);
      return {name:m[1],header:s.slice(m.index,e),start:m.index};
    });
  }
  function binderNames(t) {
    let i=0,out=[];
    while(i<t.length) {
      while(/\s/.test(t[i]||"")&&i<t.length)i++;
      if(t[i]!== "(")break;
      let start=i,depth=0;
      do { if(t[i]==="(")depth++; if(t[i]===")")depth--; i++; } while(i<t.length&&depth);
      if(depth)throw new Error("unclosed public binder");
      out.push(t.slice(start+1,i-1).split(":")[0].trim());
    }
    return {names:out,result:t.slice(i)};
  }
  function treeFromFiles(files) {
    const nodes={};
    for(const [path,body] of Object.entries(files)) {
      const parts=path.split("/"); let q=nodes;
      for(const x of parts.slice(0,-1))q=q[x]||(q[x]={});
      q[parts.at(-1)]={blob:fp(body).git_blob_sha1};
    }
    const dirs={};
    function rec(q,prefix) {
      const entries=Object.entries(q).map(([name,n])=>({name,type:n.blob?"blob":"tree",sha:n.blob||rec(n,prefix+name+"/")}));
      entries.sort((x,y)=>{const a=x.name+(x.type==="tree"?"/":""),b=y.name+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;});
      let raw=[];
      for(const e of entries)raw.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...e.sha.match(/../g).map(x=>parseInt(x,16)));
      const sha=sha1bytes([...utf8("tree "+raw.length+"\0"),...raw]);
      dirs[prefix.replace(/\/$/,"")]=sha;
      return sha;
    }
    return {sha:rec(nodes,""),dirs};
  }
  const root="research/checkpoints/f86-eight84-eight83-carry-index-repair-source-20261225";
  const candidate="6569f3cc1f37889a68fcc884a134a2e2a51cc89b";
  ck("current candidate raw commit",g.correctedCommit.sha===candidate);
  ck("current whole tree",g.correctedCommit.tree.sha==="c9045c8701f07b4ed917bd1f0af310b606b6a47f");
  ck("current sole parent preserves initial readback",eq(g.correctedCommit.parents.map(x=>x.sha),["7c2774f61b6f810ff20636aaf5a75168b950d152"]));
  ck("current packet has exactly 22 complete UTF8 bodies",Object.keys(f).length===22);
  ck("current complete payload bytes",Object.values(f).reduce((n,s)=>n+fp(s).bytes,0)===671289);
  ck("current recursive tree untruncated",g.packetTree.truncated===false);
  ck("current packet tree identity",g.packetTree.sha==="9ec5b6735afd4dcd87acfd581c376cd861fa4a86");
  const blobs=g.packetTree.tree.filter(x=>x.type==="blob"),dirs=g.packetTree.tree.filter(x=>x.type==="tree");
  ck("actual tree has 22 blobs and 3 directories",blobs.length===22&&dirs.length===3&&g.packetTree.tree.length===25);
  ck("actual tree exact file set",eq(blobs.map(x=>x.path).sort(),Object.keys(f).sort()));
  const gotTree=treeFromFiles(f);
  ck("independent complete packet Git tree reconstruction",gotTree.sha===g.packetTree.sha);
  for(const d of dirs)ck("actual subtree "+d.path,d.mode==="040000"&&gotTree.dirs[d.path]===d.sha);
  for(const b of blobs) {
    const got=fp(f[b.path]);
    ck("actual Git blob "+b.path,got.git_blob_sha1===b.sha);
    ck("actual byte length "+b.path,got.bytes===b.size);
    ck("actual regular mode "+b.path,b.mode==="100644");
  }
  const bb=json("BODY_BINDINGS.json");
  ck("BODY_BINDINGS excludes exactly itself",bb.excludes_self===true&&bb.rows.length===21&&eq(bb.rows.map(x=>x.path).sort(),Object.keys(f).filter(x=>x!=="BODY_BINDINGS.json").sort()));
  for(const b of bb.rows){bind("candidate manifest "+b.path,f[b.path],b);ck("manifest mode "+b.path,b.mode==="100644");}
  const expectedMetadata=["AUTHOR_PREPARATION_HISTORY.json","BODY_BINDINGS.json","HISTORICAL_AUTHORSHIP_CORRECTION.json","REPAIR_SCOPE.json"];
  ck("metadata-only successor exact changed paths",eq(g.correctedChanges.files.map(x=>x.filename.slice(root.length+1)).sort(),expectedMetadata));
  for(const x of g.correctedChanges.files){
    const path=x.filename.slice(root.length+1);
    ck("metadata child exact body "+path,x.filename.startsWith(root+"/")&&x.sha===fp(f[path]).git_blob_sha1);
    ck("metadata child status "+path,x.status===(path==="HISTORICAL_AUTHORSHIP_CORRECTION.json"?"added":"modified"));
  }
  ck("initial source candidate immutable identity",g.initialChanges.sha==="92c90186482d3cd889531fe1d0af7a78ff6770b8");
  ck("initial sole authentic failure parent",eq(g.initialChanges.parents.map(x=>x.sha),["12594a11dfb88c990d034a195804d8da8cd8d770"]));
  ck("initial only 21 additive source packet files",g.initialChanges.files.length===21&&g.initialChanges.files.every(x=>x.status==="added"&&x.filename.startsWith(root+"/")));
  const changedMetadata=new Set(expectedMetadata);
  for(const x of g.initialChanges.files) {
    const path=x.filename.slice(root.length+1);
    if(!changedMetadata.has(path))ck("unchanged from initial source freeze "+path,fp(f[path]).git_blob_sha1===x.sha);
  }
  const expectedAuthorities={
    prior84Review:{bytes:53307,sha256:"7c6fa73e6f4fdfd838dd61a0b90c721e46d230a3d77027a1093600dc62d0e3e1",git_blob_sha1:"6c4e315e496ec2a486eb36f1e93f9e23c0199310"},
    prior83Review:{bytes:38512,sha256:"5620c529aa37cb9c08e07d878a6debf28875483007ee69caa8597909c5fa2f66",git_blob_sha1:"002305cc10870348e0ea467d822b6350f575cba5"},
    priorControl:{bytes:284644,sha256:"b52f2fc35d8fc74e825d4bca2315321a74f0f2397fc3a722071edd5f2c89e722",git_blob_sha1:"89e1bbe831fe84c0539829fa88796410d0edb41a"},
    rootAdmission:{bytes:74647,sha256:"19594412b91f2a24fe1d376f3a0d9de90f801a24acf1bfb71737c1ced8042def",git_blob_sha1:"178d30d46429d02bdc3529b60e0fded39596eaeb"},
    originalRun:{bytes:46700,sha256:"e743da375f8f88284549d8dcfe563ed114fc33a535c955fac0b47f291860ff3c",git_blob_sha1:"7f0d72c96f4442b54df481afd13c852bb23d26f1"},
    initialScope:{bytes:2113,sha256:"d8aab7ae26f4223fbe1406654490372a50e28049383d52f6f6d2bfd48dc50636",git_blob_sha1:"55ab338afa1c62cec7906135240a5e68c896e594"},
    initialBindings:{bytes:5428,sha256:"b922195ae824ed0caed7712ea6dcc4be0b339ed1d2a61baee4a300bca1e0cd54",git_blob_sha1:"d8f6e506a62ea9da14d405eed3c2ac82e842e790"}
  };
  for(const [name,want]of Object.entries(expectedAuthorities))bind("genuine whole authority "+name,a[name],want);
  const reviews=[aj("prior84Review"),aj("prior83Review")],control=aj("priorControl"),admission=aj("rootAdmission"),run=aj("originalRun");
  for(let i=0;i<2;i++){
    ck("genuine prior source schema "+i,reviews[i].schema===1&&reviews[i].status==="PASS_UNCOMPILED");
    const changes=i===0?g.prior84ReviewChanges:g.prior83ReviewChanges;
    ck("prior source review actual Git identity "+i,changes.files.some(x=>x.sha===expectedAuthorities[i===0?"prior84Review":"prior83Review"].git_blob_sha1&&x.filename.endsWith("/INDEPENDENT_SOURCE_REVIEW.json")));
  }
  ck("genuine historical control approval status",control.status==="PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE");
  ck("genuine historical control scope",eq(control.approved_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
  ck("genuine historical control actual added Git report",g.priorControlChanges.files.some(x=>x.sha===expectedAuthorities.priorControl.git_blob_sha1&&x.status==="added"));
  ck("genuine root three-object admission actual Git report",g.rootAdmissionChanges.files.some(x=>x.sha===expectedAuthorities.rootAdmission.git_blob_sha1&&x.status==="added"));
  ck("root three-object admission status",admission.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  ck("root three-object prior scope",eq(admission.original_scope,{accepted_inputs:43,new_modules:3,new_endpoints:3,native_stages:9})&&admission.targets.length===3);
  const scope=json("REPAIR_SCOPE.json"),fix=json("HISTORICAL_AUTHORSHIP_CORRECTION.json"),initialScope=aj("initialScope");
  ck("initial misattribution preserved",initialScope.prior_roles.original_eighty_three_source_author==="cap_continuation");
  ck("corrected actual Eight83 author",scope.prior_roles.original_eighty_three_source_author===reviews[1].source_author&&reviews[1].source_author==="root/uniform_gluing");
  ck("corrected actual Eight83 reviewer",scope.prior_roles.original_eighty_three_source_reviewer===reviews[1].reviewer&&reviews[1].reviewer==="root/cap_continuation");
  const expectedScope=JSON.parse(a.initialScope);
  expectedScope.prior_roles.original_eighty_three_source_author="root/uniform_gluing";
  expectedScope.prior_roles.original_eighty_three_source_reviewer="root/cap_continuation";
  ck("exact semantic scope correction only",eq(scope,expectedScope));
  bind("historical scope before",a.initialScope,fix.before_file);
  bind("historical scope after",f["REPAIR_SCOPE.json"],fix.after_file);
  ck("metadata fix has no source or type change",fix.source_audit_types_supports_and_edit_groups_changed===false);
  ck("metadata historical author authority body exact",eq(Object.fromEntries(["bytes","sha256","git_blob_sha1"].map(k=>[k,fix.authority[k]])),expectedAuthorities.prior83Review));
  ck("metadata original immutable candidates retained",fix.original_candidate===g.initialChanges.sha&&fix.original_readback===g.correctedCommit.parents[0].sha);
  const preparation=json("AUTHOR_PREPARATION_HISTORY.json");
  ck("author's metadata-format validation correction preserved",preparation.metadata_check_preparation_error.status==="CORRECTED_BEFORE_ANY_GIT_MUTATION");
  ck("current scope no execution or acceptance",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.P196_status==="UNDECIDED"&&Object.values(scope.execution).every(x=>x===0));
  ck("resource limits unchanged from genuine prior controls",eq(scope.limits,control.approved_limits));
  const delta=json("SOURCE_DELTA.json"),types=json("PUBLIC_TYPES.json").types,targetFindings=[];
  ck("two exact module deltas only",delta.schema===1&&delta.modules.length===2&&delta.all_other_source_bytes_unchanged===true);
  const expectedNames=["OuterElevenTenEightSixteenEightyFourSupport","OuterElevenTenEightSixteenEightyThreeSupport"];
  const expectedBinders=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  for(let j=0;j<2;j++){
    const d=delta.modules[j],name=expectedNames[j],mod="P196.Actual196NongrowthAdjacency."+name;
    const s=f["draft/"+name+".lean.txt"],old=f["original/"+name+".lean.txt"],audit=f["draft/"+name+".audit.lean.txt"],oldAudit=f["original/"+name+".audit.lean.txt"],pr=reviews[j],pt=types[j];
    ck(name+" exact module",d.name===name&&pt.module===mod&&pr.module===mod);
    bind(name+" current full source",s,d.current);
    bind(name+" original full source",old,d.old);
    bind(name+" literal full audit",audit,d.audit);
    bind(name+" original source genuine approval",old,pr.source);
    bind(name+" unchanged audit genuine approval",audit,pr.audit);
    ck(name+" audit body unchanged",audit===oldAudit);
    ck(name+" exactly two bounded edit groups",d.groups.length===2&&eq(d.groups.map(x=>x.id),["hC10","hD10"]));
    const value=j===0?12:7,constant=j===0?4:14;
    const expectedIns=[
      "    change "+value+" % 10 + ("+value+" + carry B (N - 11)) % 10 =\n      "+constant+" + carry B (N - 11)\n",
      "    change ("+constant+" + carry B (N - 11) + 1) % 10 +\n      ("+constant+" + carry B (N - 11) + carry (nextColumns B N) (N - 11)) % 10 =\n      9 + 2 * carry B (N - 11) + carry (nextColumns B N) (N - 11)\n"
    ];
    let forward=old,backward=s;
    for(let k=0;k<2;k++){
      const ed=d.groups[k];
      ck(name+" insertion literal "+k,ed.insertion===expectedIns[k]);
      ck(name+" unique old span "+k,count(old,ed.before)===1);
      ck(name+" unique new span "+k,count(s,ed.after)===1);
      ck(name+" edit is insertion only "+k,ed.after.replace(ed.insertion,"")===ed.before&&count(ed.after,ed.insertion)===1);
      ck(name+" unchanged bounds/tactic after insertion "+k,ed.after.endsWith(ed.before.slice(ed.before.indexOf("    have hb :="))));
      forward=forward.replace(ed.before,ed.after);
      backward=backward.replace(ed.after,ed.before);
    }
    ck(name+" complete forward reconstruction",forward===s);
    ck(name+" complete inverse reconstruction",backward===old);
    ck(name+" only expected byte increase",fp(s).bytes-fp(old).bytes===expectedIns.reduce((n,x)=>n+fp(x).bytes,0));
    ck(name+" no added axiom, sorry or native tactic",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s));
    const hd=declarations(s),ho=declarations(old);
    ck(name+" complete theorem declaration count",hd.length===(j===0?23:42)&&ho.length===hd.length);
    for(let k=0;k<ho.length;k++)ck(name+" exact theorem header "+ho[k].name,hd[k].name===ho[k].name&&hd[k].header===ho[k].header);
    const byPattern=s=>[...s.matchAll(/^(?:private\s+)?(?:theorem|lemma)\s+[^\s(]+[\s\S]*?:=\s*by/gm)].map(m=>m[0]);
    ck(name+" historical by-pattern count accurately qualified",byPattern(old).length===pt.theorem_header_count&&pt.theorem_header_count===(j===0?22:41));
    ck(name+" term-style row_bit independently counted",hd.some(x=>x.name==="row_bit")&&s.includes(": carry q i ≤ 1 :=\n  carry_bounded q L hq.2.2.1 i hi"));
    const pub=hd.find(x=>x.name.startsWith("actual196_")),pubOld=ho.find(x=>x.name.startsWith("actual196_"));
    const declaration=pub.header.trimEnd(),fullType=declaration.slice(("theorem "+pub.name).length);
    const ai=audit.indexOf("\nexample\n")+1,ae=audit.indexOf(" := by",ai),auditType=audit.slice(ai+"example".length,ae);
    ck(name+" complete public suffix exact",s.slice(pub.start)===old.slice(pubOld.start));
    bind(name+" full public suffix",s.slice(pub.start),pt.public_suffix);
    ck(name+" metadata public header exact",declaration===pt.source_header);
    ck(name+" exact prior complete source type including LF",fullType===pr.complete_source_type&&fullType.startsWith("\n"));
    ck(name+" exact prior literal audit type including LF",auditType===pr.complete_literal_audit_type&&auditType.startsWith("\n"));
    ck(name+" literal audit calls exact complete endpoint",audit.includes("  exact "+pr.endpoint+" ")||audit.includes("  exact "+pr.endpoint+"\n"));
    const bn=binderNames(fullType);
    ck(name+" unchanged original 17 binder names",eq(bn.names,expectedBinders));
    ck(name+" original 14 premises",bn.names.filter(x=>!["t","d","L"].includes(x)).length===14);
    const five=":\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →";
    ck(name+" exact five conclusion implications",bn.result.startsWith(five));
    ck(name+" support predicates and option/import prefix unchanged",s.slice(0,s.indexOf("private theorem"))===old.slice(0,old.indexOf("private theorem")));
    ck(name+" import list unchanged",eq(imports(s),imports(old)));
    ck(name+" audit imports exactly selected module",eq(imports(audit),[mod]));
    ck(name+" source import ordered predecessor",eq(imports(s),[j===0?"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport"]));
    for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck(name+" unchanged option "+line,s.includes(line)&&old.includes(line));
    ck(name+" unchanged generic nongrowing emission index",s.includes("(q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10"));
    ck(name+" exact matching carry bound indices",d.groups.every(x=>x.after.includes("row_bit B N hB (N - 11) (Nat.sub_le N 11)")));
    ck(name+" bound on same second row",d.groups[1].after.includes("row_bit (nextColumns B N) N hC (N - 11) (Nat.sub_le N 11)"));
    ck(name+" original actual vs preventative classification",d.status===(j===0?"OBSERVED_ERROR_REPAIR":"STATIC_ONLY_PREVENTIVE_REPAIR")&&d.original_native_attempts===(j===0?1:0)&&d.current_native_attempts===0);
    targetFindings.push({module:mod,endpoint:pr.endpoint,source:fp(s),audit:fp(audit),complete_source_type:fullType,complete_literal_audit_type:auditType,public_telescope:fullType.slice(0,fullType.indexOf(" :\n")),full_public_suffix:fp(s.slice(pub.start)),all_theorem_headers:hd.length,historical_by_pattern_matches:pt.theorem_header_count,classification:d.status});
  }
  bind("Lean 4.19 exact change tactic API",changeAPI,{bytes:2908,sha256:"9611281f63b5b8515ee68a05924e9cdd68bed404bf0a770d5c537a61cb6c71a2",git_blob_sha1:"03796f73921388657d66d1309cf26e7f4af8945d"});
  ck("change API requires definitional equality",changeAPI.includes("unless ← isDefEq p e do")&&changeAPI.includes("is not definitionally equal to target"));
  ck("change API replaces target definitionally",changeAPI.includes("mvarId.replaceTargetDefEq tgt'"));
  const accepted=json("authority/ACCEPTED46_INPUTS.json"),closure=json("EXACT_SOURCE_CLOSURE.json"),receipt=json("ORIGINAL_FAILURE_RECEIPT.json");
  ck("accepted46 complete bytes match genuine prior approval",fp(f["authority/ACCEPTED46_INPUTS.json"]).sha256===control.approved_immutable_input_sha256["accepted_imports.json"]);
  ck("closure complete bytes match genuine prior approval",fp(f["EXACT_SOURCE_CLOSURE.json"]).sha256===control.approved_immutable_input_sha256["EXACT_SOURCE_CLOSURE.json"]);
  ck("accepted46 unique records",accepted.imports.length===46&&new Set(accepted.imports.map(x=>x.module)).size===46);
  ck("no current pending imported objects",accepted.pending_roots.length===0&&closure.pending_inputs===0);
  ck("no old source or replay action",accepted.old_source_compilations===0&&accepted.old_replays===0);
  const graph={};
  for(const r of accepted.imports)graph[r.module]=r.imports;
  for(const t of targetFindings)graph[t.module]=imports(f["draft/"+t.module.split(".").at(-1)+".lean.txt"]);
  ck("all 48 exact import lists reconstructed",eq(graph,closure.graph)&&Object.keys(graph).length===48);
  ck("48 graph node records",closure.nodes.length===48);
  for(const n of closure.nodes)ck("graph node "+n.module,eq(graph[n.module],n.imports)&&n.role===(targetFindings.some(x=>x.module===n.module)?"new_selected_target":"accepted_input"));
  const edges=Object.entries(graph).flatMap(([from,im])=>im.map(to=>({from,to})));
  const proj=edges.filter(e=>e.to.startsWith("P196.")),std=edges.filter(e=>!e.to.startsWith("P196."));
  const sorted=e=>e.map(x=>x.from+" -> "+x.to).sort();
  ck("complete exact 84 project edges",proj.length===84&&eq(sorted(proj),sorted(closure.project_edges)));
  ck("complete exact five Std edges",std.length===5&&std.every(x=>x.to==="Std")&&eq(sorted(std),sorted(closure.standard_edges)));
  ck("46 accepted plus two selected only",closure.accepted_inputs===46&&closure.new_modules===2&&closure.endpoints===2&&closure.native_stages===6);
  ck("selected module order preserved",eq(closure.ordered_targets,targetFindings.map(x=>x.module)));
  for(const e of proj)ck("resolved project import "+e.from+" -> "+e.to,Object.hasOwn(graph,e.to));
  const ext=accepted.chain3_extension_authority;
  ck("current three-object admission exact receipt",ext.root_native_admission.commit==="1ac2858c27029f8b59831ef59f09e1a9655972d9"&&ext.root_native_admission.sha256===fp(a.rootAdmission).sha256);
  ck("only original three objects appended to old43",ext.current_accepted_inputs===46&&ext.old43_import_records_unchanged===true&&ext.three_saved_original_objects_only===true);
  for(const t of admission.targets){
    const r=accepted.imports.find(x=>x.module===t.module);
    ck("admitted input present "+t.module,!!r);
    if(!r)continue;
    for(const k of ["source","object"]){
      ck("admitted "+k+" bytes "+t.module,r[k].bytes===t[k].bytes);
      ck("admitted "+k+" hash "+t.module,r[k].sha256===t[k].sha256);
      ck("admitted "+k+" Git "+t.module,r[k].git_blob===t[k].git_blob_sha1);
      ck("admitted "+k+" original recovery "+t.module,r[k].commit===t[k].recovery_commit&&r[k].path===t[k].repository_path);
      ck("admitted "+k+" historical mode "+t.module,r[k].original_mode===420);
    }
    ck("admitted exact full target record "+t.module,eq(r.original_acceptance.root_accepted_target,t));
    ck("admitted trace null remains unknown "+t.module,r.original_acceptance.original_trace_sha256===null&&t.trace_sha256===null);
    ck("admitted replay key null remains unknown "+t.module,r.original_acceptance.original_provider_replay_key===null&&t.canonical_replay_key===null);
    ck("admitted earlier source not scheduled "+t.module,!closure.ordered_targets.includes(t.module));
  }
  ck("complete original failed run exact Git body",g.failureChanges.files.some(x=>x.sha===fp(a.originalRun).git_blob_sha1));
  ck("failure original head/run identity",run.source_commit===receipt.original.head&&receipt.original.run===51951617398&&receipt.original.job===160624571982&&receipt.original.attempt===1);
  ck("failure terminal no acceptance",run.status==="failed"&&receipt.status==="ACTUAL_FIRST_COMPILE_FAILED_NO_NEW_NATIVE_ACCEPTANCE");
  ck("failure only first compile launched",run.stages.length===1&&run.native_processes_started===1&&run.native_launch_attempts===1&&run.targets.length===0);
  const st=run.stages[0];
  ck("failure first stage exact module/stage/exit",st.module===targetFindings[0].module&&st.stage==="compile"&&st.status==="failed"&&st.returncode===1);
  ck("failure elapsed value matches raw receipt",st.seconds===receipt.compile_seconds);
  ck("failure full log exact",fp(f["original/EightyFour.compile.log"]).sha256===st.log_sha256&&st.log_sha256===receipt.compiler_error_log.sha256);
  const log=f["original/EightyFour.compile.log"];
  ck("exact two original arithmetic errors",count(log,": error:")===2&&log.includes(":373:4: error: omega")&&log.includes(":380:4: error: omega"));
  ck("original first carry syntactic mismatch recorded",log.includes("carry B (N - 11)")&&log.includes("carry B (N - (10 + 1))"));
  ck("original next-row carry syntactic mismatch recorded",log.includes("carry (nextColumns B N) (N - 11)")&&log.includes("carry (nextColumns B N) (N - (10 + 1))"));
  ck("failed error-recovery sorryAx never accepted",log.includes("sorryAx")&&receipt.diagnosis.sorryAx.includes("rejected"));
  ck("no later proof stages or objects",receipt.new_objects===0&&receipt.official_replays===0&&receipt.imported_audits===0&&receipt.eighty_three_stages===0);
  ck("spent log and untouched artifact history",receipt.original.log_calls_spent===1&&receipt.original.artifact_calls_spent===0&&receipt.original.artifact_id===17913428082);
  ck("projection preserves exactly seven absent later outputs",receipt.full_original_projection.transport_complete===true&&receipt.full_original_projection.missing_files.length===7&&receipt.full_original_projection.native_acceptance_claimed===false);
  for(const b of receipt.bindings){
    let body;
    if(b.path.endsWith("/evidence/run.json"))body=a.originalRun;
    else if(b.path.endsWith("/evidence/OuterElevenTenEightSixteenEightyFourSupport.compile.log"))body=f["original/EightyFour.compile.log"];
    else if(b.path.includes("/lean/Audits/"))body=f["original/"+b.path.split("/").at(-1).replace(".lean",".audit.lean.txt")];
    else if(b.path.includes("/lean/P196/"))body=f["original/"+b.path.split("/").at(-1)+".txt"];
    if(body!==undefined){bind("selected original projection "+b.path,body,b);ck("selected original zip mode "+b.path,b.original_zip_mode===420);}
  }
  ck("failed run accepted snapshot and link counts",Object.keys(run.accepted_import_snapshot).length===46&&Object.keys(run.accepted_import_links).length===46);
  for(const r of accepted.imports){
    const path=r.module.replaceAll(".","/")+".olean",link=run.accepted_import_links[path];
    ck("original46 object snapshot "+r.module,run.accepted_import_snapshot[path]===r.object.sha256);
    ck("original46 object link hash "+r.module,!!link&&link.object_sha256===r.object.sha256);
    ck("original46 link target path "+r.module,!!link&&link.target.endsWith("/"+path));
    ck("original46 source descriptor well-bound "+r.module,Number.isSafeInteger(r.source.bytes)&&r.source.bytes>0&&/^[0-9a-f]{64}$/.test(r.source.sha256));
    ck("original46 object descriptor well-bound "+r.module,Number.isSafeInteger(r.object.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object.sha256));
  }
  for(const [label,post]of [["stage",st.postcheck],["latest",run.latest_postcheck]]){
    ck(label+" original preservation passed",post.status==="passed"&&post.accepted_import_count===46&&post.actual_link_count===46);
    ck(label+" all inventory/root/mode failures empty",post.failures.length===0&&post.mode_failures.length===0&&post.restored_objects.status==="passed"&&post.restored_objects.count===46&&Object.keys(post.new_object_hashes).length===0);
    ck(label+" original runtime5151 unchanged",post.runtime.status==="passed"&&post.runtime.actual_entries===5151&&post.runtime.declared_records===5145);
    ck(label+" runtime exact before/after inventory digest",post.runtime.expected_records_sha256===post.runtime.actual_records_sha256);
    ck(label+" runtime no missing/extra/changed entries",post.runtime.missing.length===0&&post.runtime.extra.length===0&&post.runtime.changed.length===0);
  }
  ck("unknown runtime provenance fields not invented",run.original_unknown_runtime_fields_preserved===true);
  ck("no old compile/replay/canonical mutation",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_DATA_REVIEW":"PASS_DATA_REVIEW",candidate,checks_count:checks.length,passed:checks.length-failed.length,failed,checks,target_findings:targetFindings,
    qualifications:[
      "DATA predicates authenticate source identities, exact changes and prior authorities; they do not execute or elaborate Lean.",
      "Manual current-source assessment separately checks definitional normalization of 10+1 to11 and unchanged carry bounds. No finite model or accepted proof is rerun.",
      "Author by-pattern selector has22/41 matches. Complete declaration parsing has23/42 headers, including term-proof row_bit; all complete headers are unchanged.",
      "Eight84 repairs actual original compile errors. Eight83 is STATIC_ONLY with zero original/current native attempts.",
      "Old physical accepted objects and runtime binaries are not newly fetched or rehashed. Authenticated original snapshot/link/root/runtime receipts and the genuine prior controls/admission are joined exactly.",
      "Historical missing modes/null fields and audit-prefix qualifications remain in the unchanged accepted manifest and genuine admission. Current Git100644 is not substituted for historical provider modes.",
      "Original artifact17913428082 remains unacquired; saved job-log projection is not a whole-archive custody claim.",
      "No current source/control/native acceptance beyond uncompiled source review is inferred."
    ]};
}

