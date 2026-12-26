function verifyZeroTailFalseCurrent(files, git, H, buildGitTree) {
  const checks=[], ck=(id,condition)=>checks.push({id,passed:!!condition});
  const js=p=>JSON.parse(files[p]), equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const paths=Object.keys(files).sort(), rows=git.packet.tree.filter(x=>x.type==="blob");
  ck("complete:96-current-bodies",paths.length===96&&rows.length===96&&!git.packet.truncated);
  ck("actual:candidate",git.raw.sha==="635a98cc7b08e84f38dfd44d6eb1113252e01fa0");
  ck("actual:sole-parent",equal(git.raw.parents.map(x=>x.sha),["3676334e2098aa60ef85560904f2f52d5b21310c"]));
  ck("actual:91-additions",git.normal.files.length===91&&git.normal.files.every(x=>x.status==="added"&&x.filename.startsWith(git.root+"/")));
  ck("actual:early-parent-is-failure",equal(git.earlyRaw.parents.map(x=>x.sha),["9aab44d163ba2efde1180a2a71176bd336cd8506"]));
  ck("actual:exact-path-set",equal(paths,rows.map(x=>x.path).sort()));
  const computed=[];
  for(const row of rows){
    const body=files[row.path], f=H.fingerprint(body);
    ck("git:"+row.path+":mode",row.mode==="100644");
    ck("git:"+row.path+":size",row.size===f.bytes);
    ck("git:"+row.path+":blob",row.sha===f.git_blob_sha1);
    computed.push({path:row.path,...f});
  }
  ck("actual:whole-byte-count",computed.reduce((s,x)=>s+x.bytes,0)===2557431);
  const tree=buildGitTree(computed,H);
  ck("actual:recursive-root",tree.sha===git.packet.sha&&tree.sha==="b14d216e3e571ada8c435cc2e5ac3a1ac98caae2");
  for(const t of tree.trees){if(t.path)ck("actual:subtree:"+t.path,git.packet.tree.some(x=>x.type==="tree"&&x.path===t.path&&x.sha===t.sha));}
  for(const [name,omitted] of [["BODY_BINDINGS.json",["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]],["SOURCE_MANIFEST.json",["SOURCE_MANIFEST.json"]]]){
    const map=js(name).files;
    ck("map:"+name+":paths",equal(map.map(x=>x.path).sort(),paths.filter(p=>!omitted.includes(p))));
    for(const row of map){const f=H.fingerprint(files[row.path]);ck("map:"+name+":"+row.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>row[k]===f[k]));}
  }
  const t=js("PUBLIC_TYPES.json"),s=files[t.source.file],audit=files[t.audit.file],old=files["failure/ORIGINAL_SOURCE.lean.txt"],d=js("EXACT_SOURCE_DELTA.json");
  ck("source:exact-current-hash",H.fingerprint(s).sha256==="8e16e5407a3d7e2f109592178c772c3625a7d00210a15327863a213434562aba"&&H.fingerprint(s).bytes===28061);
  ck("source:exact-original-hash",H.fingerprint(old).sha256==="5d814fa1a45a61d9fda8863368063d7c4f72ea807389173b2236a36b9e23a7a8"&&H.fingerprint(old).bytes===28048);
  const before="      exact not_compatible_fourteen_seventeen hbad",after="      exact False.elim (not_compatible_fourteen_seventeen hbad)";
  ck("delta:one-literal-term",d.groups.length===1&&d.groups[0].before===before&&d.groups[0].after===after);
  ck("delta:unique-old",old.split(before).length===2);ck("delta:unique-new",s.split(after).length===2);
  ck("delta:full-forward",old.replace(before,after)===s);ck("delta:full-inverse",s.replace(after,before)===old);
  ck("delta:13-bytes",H.fingerprint(s).bytes-H.fingerprint(old).bytes===13);
  function decls(x){const ms=[...x.matchAll(/^(?:private\s+)?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{const b=x.slice(m.index,i+1<ms.length?ms[i+1].index:x.length),a=b.indexOf(":=");return {name:m[1],header:b.slice(0,a),block:b};});}
  const ds=decls(s),os=decls(old),decl=js("DECLARATION_BINDINGS.json");
  ck("declarations:31",ds.length===31&&os.length===31&&decl.declarations.length===31);
  for(let k=0;k<ds.length;k++){
    const a=ds[k],b=os[k],binding=decl.declarations[k];
    ck("declaration:"+a.name+":name",a.name===b.name&&a.name===binding.name);
    ck("declaration:"+a.name+":header",a.header===b.header);
    ck("declaration:"+a.name+":only-private-body",a.name==="zero_five_scalar"?a.block!==b.block:a.block===b.block);
    ck("declaration:"+a.name+":bound-header",H.fingerprint(a.header).sha256===binding.current_header.sha256);
  }
  const publicBlock=ds.at(-1).block;
  ck("public:whole4195-exact",publicBlock===os.at(-1).block&&H.fingerprint(publicBlock).bytes===4195);
  const marker="theorem "+t.endpoint.split(".").at(-1),type=s.split(marker)[1].split(" := by")[0],literal=audit.split("\nexample")[1].split(" := by")[0];
  ck("type:exact-source",type===t.complete_source_type);ck("type:exact-literal",literal===t.complete_literal_audit_type);
  ck("type:initial-LF",type.startsWith("\n")&&literal.startsWith("\n"));
  ck("type:original17",([...t.public_telescope.matchAll(/\([A-Za-z0-9_]+\s*:/g)]).length===17);
  ck("type:original14",([...t.public_telescope.matchAll(/\(h[A-Za-z0-9_]*\s*:/g)]).length===14);
  ck("type:five-conclusion-implications",t.conclusion_implications===5&&t.new_premises===0&&type.startsWith(t.public_telescope));
  ck("audit:whole-original-unchanged",audit===files["failure/ORIGINAL_FULL_TYPE_AUDIT.lean.txt"]&&H.fingerprint(audit).sha256==="874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611");
  ck("audit:one-example-one-axiom",audit.split("\nexample").length===2&&equal([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.endpoint]));
  const prior=js("history/PRIOR_INDEPENDENT_SOURCE_REVIEW.json");
  ck("prior:genuine9ec-body",H.fingerprint(files["history/PRIOR_INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="33cf957c0a3e33c385a8190a6c7ba52d49f367a7c466fd25686ec7e62308b5c4");
  ck("prior:old-candidate-only",prior.candidate.commit==="f4f12b94ce941472a744f712eb0c30eb6929dfd1"&&prior.source.sha256===H.fingerprint(old).sha256&&prior.source.sha256!==H.fingerprint(s).sha256);
  for(const k of ["complete_source_type","complete_literal_audit_type","public_telescope"])ck("prior:type:"+k,prior[k]===t[k]);
  ck("logic:negative-branch-goal",s.includes("have hc0 : c = 0 := by\n    by_cases hnot : c = 0\n    · exact hnot"));
  ck("logic:unchanged-contradiction",s.includes("private theorem not_compatible_fourteen_seventeen : ¬ Compatible 14 17 := by\n  decide"));
  ck("logic:actual-contradiction-applied",s.includes("have hbad := hCompatible\n      rw [hqEight] at hbad\n"+after));
  const acceptedQ="reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenQFiveSixSupport.lean";
  ck("logic:core-eliminator-existing-accepted-API",files[acceptedQ].includes("exact False.elim (hnot hhigh.2)"));
  const plain=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("proof:no-escape",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(plain));
  ck("imports:exact-single-accepted",equal([...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport"]));
  const failure=js("failure/ROOT_NATIVE_FAILURE.json"),log=files["failure/ORIGINAL_COMPILE.log"],stage=failure.actual_stages[0];
  ck("failure:original-source-audit",failure.source.sha256===H.fingerprint(old).sha256&&failure.audit.sha256===H.fingerprint(audit).sha256);
  ck("failure:original-log-binding",failure.compile_log.sha256===H.fingerprint(log).sha256&&H.fingerprint(log).bytes===507);
  ck("failure:actual-one-compile",failure.actual_stages.length===1&&stage.stage==="compile"&&stage.returncode===1&&stage.status==="failed");
  ck("failure:actual-run",failure.original.run===51968043033&&failure.original.job===160676290798&&failure.original.attempt===1&&failure.original.head==="67b4f612540276e33628c9f616bb6466c65a0046");
  ck("failure:exact-type-diagnostic",log.includes(":376:6: error: type mismatch")&&log.includes("False : Prop\nbut is expected to have type\n  c = 0 : Prop"));
  ck("failure:no-acceptance",failure.accepted_new_modules===0&&failure.accepted_new_endpoints===0&&failure.sorryAx_accepted===false&&failure.native_acceptance===null);
  ck("failure:original-endpoints-closed",failure.original.log_calls_spent===1&&failure.original.artifact_calls_spent===0&&failure.original.full_original_zip_custody===false);
  ck("failure:46-preserved",stage.postcheck.status==="passed"&&stage.postcheck.accepted_import_count===46&&stage.postcheck.actual_link_count===46&&stage.postcheck.failures.length===0&&stage.postcheck.restored_objects.status==="passed"&&stage.postcheck.mode_failures.length===0);
  ck("failure:runtime-preserved",stage.postcheck.runtime.status==="passed"&&stage.postcheck.runtime.actual_entries===5151&&stage.postcheck.runtime.missing.length===0&&stage.postcheck.runtime.extra.length===0&&stage.postcheck.runtime.changed.length===0);
  ck("failure:no-new-object",Object.keys(stage.postcheck.new_object_hashes).length===0);
  ck("failure:three-unreached-outputs",failure.projection.missing.length===3&&failure.projection.missing.some(x=>x.path.endsWith(".olean"))&&failure.projection.missing.some(x=>x.path.endsWith(".official_replay.log"))&&failure.projection.missing.some(x=>x.path.endsWith(".imported_audit.log")));
  const input=js("INPUT_BINDINGS.json"),old45=js("authority/ORIGINAL_INPUT_SPEC45.json"),closure=js("EXACT_SOURCE_CLOSURE.json"),q=js("authority/QFIVESIX_ROOT_ACCEPTANCE.json");
  ck("intake:unchanged45-records",equal(input.accepted_records.slice(0,45),old45.imports));
  ck("intake:46accepted",input.accepted_records.length===46&&input.accepted_inputs===46&&input.pending_inputs===0&&input.pending_dependencies.length===0);
  ck("intake:QFive-original-source",input.accepted_records[45].source.sha256===q.source.sha256&&H.fingerprint(files[acceptedQ]).sha256===q.source.sha256);
  ck("intake:QFive-original-object",input.accepted_records[45].object.sha256===q.object.sha256);
  ck("intake:QFive-genuine-root",H.fingerprint(files["authority/QFIVESIX_ROOT_ACCEPTANCE.json"]).sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab");
  const graph={};for(const r of input.accepted_records){
    const path="reference/accepted_sources/"+r.module.replaceAll(".","/")+".lean",body=files[path];
    const actualImports=[...body.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);graph[r.module]=actualImports;
    ck("accepted:"+r.module+":source",H.fingerprint(body).sha256===r.source.sha256&&H.fingerprint(body).bytes===r.source.bytes);
    ck("accepted:"+r.module+":imports",equal(actualImports,r.imports));
    ck("accepted:"+r.module+":provider-record",!!r.original_acceptance&&typeof r.object.sha256==="string"&&typeof r.object.bytes==="number");
  }
  graph[t.module]=[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck("closure:exact-graph",equal(Object.keys(graph).sort(),Object.keys(closure.graph).sort())&&Object.keys(graph).every(k=>equal(graph[k],closure.graph[k])));
  const done=new Set(),active=new Set();let cycle=false,missing=false;function visit(m){if(m==="Std"||m==="Init")return;if(active.has(m)){cycle=true;return;}if(done.has(m))return;if(!graph[m]){missing=true;return;}active.add(m);for(const child of graph[m])visit(child);active.delete(m);done.add(m);}visit(t.module);
  ck("closure:47-reachable-acyclic",!cycle&&!missing&&done.size===47&&Object.keys(graph).length===47);
  const edges=Object.entries(graph).flatMap(([from,ds])=>ds.map(to=>({from,to,kind:to==="Std"||to==="Init"?"standard":"project"})));
  ck("closure:83project5standard",edges.filter(x=>x.kind==="project").length===83&&edges.filter(x=>x.kind==="standard").length===5&&closure.project_edges===83&&closure.standard_edges===5);
  ck("closure:exact-edge-set",equal(edges.map(x=>x.from+" -> "+x.to).sort(),closure.edges.map(x=>x.from+" -> "+x.to).sort()));
  ck("closure:single-uncompiled-target",closure.new_modules===1&&closure.accepted_inputs===46&&closure.pending_inputs===0&&closure.new_target.module===t.module);
  const ready=js("READINESS.json"),scope=js("REPAIR_SCOPE.json");
  ck("qualification:source-only",ready.current_independent_source_review===null&&ready.controls===null&&ready.native_receipt===null&&ready.accepted_target_object===null&&scope.native_processes===0&&scope.model_runs===0&&scope.ref_changes===0);
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_INDEPENDENT_DATA":"FAIL_INDEPENDENT_DATA",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,execution:{Lean:0,model:0,controller:0,project_helper:0,original_endpoint:0,ref_mutation:0}};
}
