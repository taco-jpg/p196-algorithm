(function check(I,H,U){
  const records=[];
  const norm=s=>s.replace(/\s+/g,"");
  function ck(id,pass,evidence){records.push({id,pass:!!pass,evidence});}
  function eq(a,b){
    if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;
    if(Array.isArray(a)!==Array.isArray(b))return false;
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));
  }
  const pinok=(raw,p)=>["bytes","sha256","git_blob"].every(k=>H.textPin(raw)[k]===p[k]);
  ck("schema",I.schema==="p196-five-earlier-tables-native-packaging-input-v1",I.schema);
  for(const [r,f]of Object.entries(I.files))ck("output pin:"+r,pinok(f.raw,f.pin),f.pin);
  const D=JSON.parse(I.files.dependency.raw),A=JSON.parse(I.files.sourceArchive.raw),
    C=JSON.parse(I.files.commands.raw),B=JSON.parse(I.files.ownerBindings.raw),
    O=JSON.parse(I.reused.dependency.raw),T=JSON.parse(I.reused.commands.raw),M=I.files.materializer.raw;
  ck("reuse dependency pin",pinok(I.reused.dependency.raw,I.reused.dependency.pin),I.reused.dependency.pin);
  ck("reuse commands pin",pinok(I.reused.commands.raw,I.reused.commands.pin),I.reused.commands.pin);
  ck("exact dependency identity",eq(D.dependency,O.dependency),{source:D.dependency.source,object:D.dependency.object,trace:D.dependency.trace,acceptedKey:D.dependency.acceptedKey});
  const expectedRuntime=JSON.parse(JSON.stringify(O.runtime));expectedRuntime.kernelChecker.argvTemplate=["{checker}","-v","{module}"];
  ck("exact runtime identity",eq(D.runtime,expectedRuntime),{compiler:D.runtime.compiler,kernelChecker:D.runtime.kernelChecker,manifest:D.runtime.runtimeManifestSHA256,export:D.runtime.runtimeExportReceiptSHA256});
  ck("one project dependency",D.scope.projectDependencies===1&&D.dependency.module==="P196.Agent104P620Witness.PrefixInverse"&&eq(D.dependency.source.imports,["Std"]),"PrefixInverse plus existing runtime Std");
  ck("five targets",D.targets.length===5&&I.selected.length===5&&A.targets.length===5,"distinct from a172 and49dd");
  ck("fifteen endpoints forty args",D.scope.publicEndpoints===15&&D.scope.auditArguments===40&&D.scope.proposedStages===15,D.scope);
  ck("eleven source archive members",A.files.length===11&&!A.binaryObjectsIncluded,A.files.map(f=>({path:f.path,role:f.role,module:f.module})));
  ck("safe unique archive paths",new Set(A.files.map(f=>f.path)).size===A.files.length&&A.files.every(f=>!f.path.startsWith("/")&&!f.path.split("/").includes("..")),"relative paths only");
  ck("five isolated provider copies",A.acceptedDependencyCopies.length===5,A.acceptedDependencyCopies.map(c=>({module:c.module,object:c.objectDestination,trace:c.traceDestination})));
  ck("fifteen command stages",C.stages.length===15,C.stages.map(s=>s.id));
  ck("native owner365",D.nativeOwner===365&&C.nativeOwner===365&&eq(B.allowedOwners,[365]),"no other execution identity selected");
  ck("source peer pending",D.sourceReview.owner===386&&D.sourceReview.receipt===null&&D.targets.every(t=>t.peer.receipt===null),"no independent mathematical result fabricated");

  const allCwd=[],allObjects=[],allEvidence=[];
  for(let i=0;i<I.selected.length;i++){
    const expected=I.selected[i],target=D.targets[i],source=expected.source.raw,audit=expected.audit.raw;
    ck("source identity:"+expected.name,pinok(source,expected.source.pin)&&eq(target.source,expected.source.pin),expected.source.pin);
    ck("audit identity:"+expected.name,pinok(audit,expected.audit.pin)&&eq(target.audit,expected.audit.pin),expected.audit.pin);
    ck("target names:"+expected.name,target.module===expected.module&&target.namespace===expected.namespace&&A.targets[i]===expected.module,target);
    const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    ck("only PrefixInverse import:"+expected.name,eq(imports,["P196.Agent104P620Witness.PrefixInverse"]),imports);
    const publics=[...source.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]);
    ck("three expected public declarations:"+expected.name,eq(publics,target.publicNames)&&publics.length===3&&publics[0]==="checked_rows"&&publics[1]==="predecessor_supported",publics);
    let index=0;const namedAudit=audit.replace(/^example\b/gm,()=>"theorem imported"+index++);
    ck("three audit examples:"+expected.name,index===3,index);
    for(let j=0;j<3;j++){
      const s=U.signature(source,publics[j]),a=U.signature(namedAudit,"imported"+j);
      ck("full arity:"+expected.name+":"+j,s.names.length===[0,4,4][j]&&a.names.length===[0,4,4][j],{source:s.names,audit:a.names});
      ck("whole audit type:"+expected.name+":"+j,norm(s.source_type)===norm(a.source_type),{source:s.source_type,audit:a.source_type});
      const q=expected.namespace+"."+publics[j];
      ck("axiom query:"+expected.name+":"+j,audit.includes("#print axioms "+q)&&target.axiomQueries[j]===q,q);
      if(j>0)ck("full4 audit application:"+expected.name+":"+j,norm(audit).includes(norm(publics[j]+" p q hp hq")),"exact p,q,hp,hq application");
    }
    const base="targets/"+target.id,work=base+"/work",relative=target.module.replace(/\./g,"/");
    const sm=A.files.find(f=>f.path===work+"/"+relative+".lean"),am=A.files.find(f=>f.path===base+"/audit/ImportedAudit.lean");
    ck("source archive exact:"+expected.name,!!sm&&sm.content===source&&pinok(sm.content,sm.pin),sm?.path);
    ck("audit archive exact:"+expected.name,!!am&&am.content===audit&&pinok(am.content,am.pin),am?.path);
    const copy=A.acceptedDependencyCopies[i];
    ck("provider copy destinations:"+expected.name,copy.module===target.module&&copy.objectDestination===work+"/P196/Agent104P620Witness/PrefixInverse.olean"&&copy.traceDestination===work+"/P196/Agent104P620Witness/PrefixInverse.trace",copy);
    ck("provider copy identities:"+expected.name,eq(copy.object,O.dependency.object)&&eq(copy.trace,O.dependency.trace),"same accepted object and trace, no acquisition/build");
    const selected=B.targets[i];
    ck("owner exact source pair:"+expected.name,selected.module===target.module&&selected.sourceGit===target.source.git_blob&&selected.auditGit===target.audit.git_blob,selected);
    const fields=["independentPeerReceipt","peerMatchesSelectedPair","priorChargeReconciliation","priorActiveSeconds","priorCleanupSeconds","executionTask","executionClaim","budget","run","cost","activation","currentObjects"];
    ck("all target bindings null:"+expected.name,fields.every(k=>selected[k]===null)&&selected.executionAuthorized===false,"including pending peer, charges, budget, objects");
    const group=C.stages.slice(i*3,i*3+3),cwd="{root}/"+work,object=cwd+"/"+relative+".olean";
    allCwd.push(cwd);allObjects.push(object);
    ck("stage triple order:"+expected.name,eq(group.map(s=>s.kind),["compile","replay","audit"]),group.map(s=>s.kind));
    const av=[
      ["{compiler}","-DwarningAsError=true","-j1","-o",object,cwd+"/"+relative+".lean"],
      ["{checker}","-v",target.module],
      ["{compiler}","-DwarningAsError=true","-j1","{root}/"+base+"/audit/ImportedAudit.lean"]
    ];
    for(let j=0;j<3;j++){
      const stage=group[j],old=T.stages[j];
      ck("exact argv:"+expected.name+":"+stage.kind,eq(stage.argv,av[j]),stage.argv);
      ck("stage isolation:"+expected.name+":"+stage.kind,stage.module===target.module&&stage.cwd===cwd&&eq(stage.environment,{LEAN_PATH:cwd,LEAN_NUM_THREADS:"1"}),{cwd:stage.cwd,environment:stage.environment});
      ck("command evidence reused:"+expected.name+":"+stage.kind,eq(stage.commandEvidence,old.evidence),stage.commandEvidence);
      ck("inactive stage:"+expected.name+":"+stage.kind,["limits","executionClaim","run","cost","activation"].every(k=>stage[k]===null),"owner must bind current controls");
      allEvidence.push(...Object.values(stage.evidencePaths));
    }
    ck("selected object path:"+expected.name,group[0].expectedNewObject===object,object);
    ck("audit required endpoints:"+expected.name,eq(group[2].requiredAxiomQueries,target.axiomQueries)&&eq(group[2].expectedFullArities,[0,4,4]),group[2].requiredAxiomQueries);
  }
  ck("five distinct work directories",new Set(allCwd).size===5,allCwd);
  ck("five distinct object paths",new Set(allObjects).size===5,allObjects);
  ck("forty-five distinct evidence paths",new Set(allEvidence).size===45,allEvidence);
  const provenance=A.files.find(f=>f.role==="acceptedSourceProvenance");
  ck("exact provider source provenance",!!provenance&&provenance.content===I.reused.provider.content&&pinok(provenance.content,I.reused.provider.pin),provenance?.pin);
  ck("provider source outside work",!!provenance&&provenance.path.startsWith("provenance/"),"no accepted-provider source is placed for compilation");
  ck("archive contains no excluded source",A.files.every(f=>f.role==="acceptedSourceProvenance"||I.selected.some(t=>t.module===f.module)),"only five new target pairs");
  ck("no excluded replay",C.stages.filter(s=>s.kind==="replay").every(s=>I.selected.some(t=>t.module===s.argv[2])),"no a172/49dd/Quartet/crop/rank/provider replay");
  const ownerNulls=["selectedOwner","preparationAuthority","currentExecutionRoute","routeReceipt","queueReconciliation","executionTask","executionClaim","executionBudget","compilerPath","checkerPath","runtimeLibraryPath","runtimeCopyAuthority","dependencyObjectPath","dependencyTracePath","dependencyCopyAuthority","activation"];
  ck("current owner fields null",ownerNulls.every(k=>B[k]===null)&&B.executionAuthorized===false&&B.oldBudgetReset===false,ownerNulls);
  ck("current dependency/runtime fields null",D.dependency.currentObjectPath===null&&D.dependency.currentTracePath===null&&D.dependency.currentCopyAuthority===null&&D.runtime.currentRuntimeAuthority===null&&D.runtime.currentRuntimeLibraryPath===null&&D.runtime.currentExecutionRoute===null,"historical acceptance is not a current copy");
  ck("no imported old budget",D.runtime.historicalLimitsNotAdopted===true&&C.budget===null&&C.cost===null,"per-target budgets owner-bound");
  ck("strict controller requirements",C.controls.stopOnFirstFailure&&C.controls.noRetryOrReset&&C.controls.preserveRawOutputsBeforeInterpretation&&C.controls.ownerMustBindPerTargetBudgets&&C.controls.requireExactIndependentSourcePeers,C.controls);
  ck("no active materializer template",M.includes('binding["executionAuthorized"] is False and binding["activation"] is None')&&M.includes('binding["selectedOwner"] == 365'),"requires current owner bindings but accepts only inactive state");
  ck("materializer exact peer requirement",M.includes('selected.get("independentPeerReceipt")')&&M.includes('selected.get("peerMatchesSelectedPair") is True'),"matched independent receipts required before staging");
  ck("materializer per-target reconciliation",M.includes('selected.get("priorChargeReconciliation")')&&M.includes('binding["oldBudgetReset"] is False'),"no silent cost reset");
  ck("materializer checks current hashes",M.includes('exact(compiler.read_bytes(), runtime["compiler"]')&&M.includes('exact(checker.read_bytes(), runtime["kernelChecker"]')&&M.includes('exact(object_data, provider["object"]')&&M.includes('exact(trace_data, provider["trace"]'),"runtime, accepted object and trace identities");
  ck("materializer fresh root only",M.includes('require(not isolated_root.exists()')&&M.includes('with path.open("xb")'),"no overwrite, no old directory reuse");
  ck("materializer does not launch processes",!/(?:\bsubprocess\b|\bPopen\b|\bos\.system\b|\bos\.exec\w*\b|\bspawn\w*\b)/.test(M),"Python source inspection only; not executed");
  ck("materializer copies only existing accepted object",M.includes('object_data = Path(binding["dependencyObjectPath"]).read_bytes()')&&M.includes('for copy in archive["acceptedDependencyCopies"]'),"five isolated copies, zero provider builds");
  ck("materializer source and path checks",M.includes('exact(data, member["pin"], member["path"])')&&M.includes('".." not in relative.parts')&&M.includes('len(source_members) == 11'),"exact ten target files plus provider provenance");
  ck("unresolved bindings cannot stage",M.includes('"missing current owner binding: "')&&M.includes('"missing absolute current path: "'),"null template is rejected without probing this session");
  ck("fifteen emitted commands only",M.includes('for stage in template["stages"]')&&M.includes('"nativeProcesses": 0'),"no command execution");
  ck("runtime identities retained in owner template",B.runtimeManifestSHA256===D.runtime.runtimeManifestSHA256&&B.runtimeExportReceiptSHA256===D.runtime.runtimeExportReceiptSHA256,"exact existing runtime binding");
  ck("one packaging build",I.build.construction.builds===1&&I.build.construction.sourceEdits===0&&I.build.construction.auditEdits===0,I.build.construction);
  ck("zero execution/research actions",["native","hostProbes","providerReplays","dependencyDiscovery","materializerRuns"].every(k=>I.current[k]===0),I.current);
  const failed=records.filter(r=>!r.pass);
  return {schema:"p196-five-earlier-tables-native-packaging-report-v1",status:failed.length?"FAIL":"PASS",checks:records.length,passed:records.length-failed.length,failed:failed.length,records,
    findings:[
      "Five exact selected source/audit pairs are unchanged.",
      "Each selected source imports only PrefixInverse; no source-rank or excluded target is in the execution archive.",
      "Fifteen public endpoints retain arities0/4/4 and forty explicit audit operands.",
      "All fifteen fully qualified axiom queries are present in the exact imported audits.",
      "The accepted PrefixInverse source/object/trace identities are reused literally from the prior sealed preparation.",
      "Lean4.19.0 compiler/checker/runtime evidence is reused without new discovery or binary acquisition.",
      "Five separate work directories, five object paths and forty-five evidence paths isolate target outputs.",
      "Fifteen proposed stages retain the historical compile/replay/audit argument forms and exact new module names.",
      "All current runtime paths, copy authority, claims, charges, budgets, activation and new objects remain unbound.",
      "Independent386 table receipts remain pending; owner staging requires exact receipt and charge bindings.",
      "The saved Python materializer stages files and emits commands only; it was not executed.",
      "No native process, host probe, accepted provider replay, inverse computation or old budget reset occurred."
    ],native:0,hostProbes:0,materializerRuns:0,mathematicalSourcePeer:"separate owner386 scope; not performed here",executionKind:"JavaScript bounded packaging/source-interface comparison only"};
})
