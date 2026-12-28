(function build(I,H,U){
  const clone=x=>JSON.parse(JSON.stringify(x));
  const pin=raw=>H.textPin(raw);
  const json=x=>JSON.stringify(x,null,2)+"\n";
  function exact(raw,p,label){
    const q=pin(raw);
    if(!["bytes","sha256","git_blob"].every(k=>q[k]===p[k]))throw Error(label+" pin mismatch");
  }
  if(I.schema!=="p196-five-earlier-tables-native-build-input-v1"||I.targets.length!==5)throw Error("build scope");
  exact(I.templateDependency.raw,I.templateDependency.pin,"template dependency");
  exact(I.templateCommands.raw,I.templateCommands.pin,"template commands");
  exact(I.reuseOrigin.raw,I.reuseOrigin.pin,"sealed reuse origin");
  exact(I.provider.content,I.provider.pin,"PrefixInverse source");
  for(const [role,f] of Object.entries(I.evidence))exact(f.raw,f.pin,"evidence "+role);
  const old=JSON.parse(I.templateDependency.raw),oldStages=JSON.parse(I.templateCommands.raw);
  const targets=I.targets.map((t,i)=>{
    exact(t.source.raw,t.source.pin,t.name+" source");
    exact(t.audit.raw,t.audit.pin,t.name+" audit");
    const imports=[...t.source.raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    if(JSON.stringify(imports)!==JSON.stringify(["P196.Agent104P620Witness.PrefixInverse"]))throw Error("unexpected import "+t.name);
    const publicNames=[...t.source.raw.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]);
    const fullArities=publicNames.map(n=>U.signature(t.source.raw,n).names.length);
    if(JSON.stringify(fullArities)!=="[0,4,4]")throw Error("public arities "+t.name);
    return {id:String(i+1).padStart(2,"0")+"-"+t.name,name:t.name,module:t.module,namespace:t.namespace,
      source:t.source.pin,audit:t.audit.pin,publicNames,fullArities,auditOperands:8,
      axiomQueries:publicNames.map(n=>t.namespace+"."+n),
      peer:{owner:386,status:"PENDING_INDEPENDENT_SOURCE_REVIEW",receipt:null},
      priorCharges:null,chargeReconciliation:null,currentObjects:null,activation:null};
  });
  const runtime=clone(old.runtime);
  runtime.kernelChecker.argvTemplate=["{checker}","-v","{module}"];
  const dependency={schema:"p196-five-earlier-tables-native-dependency-binding-v1",
    status:"HISTORICAL_EXACT_DEPENDENCY_CURRENT_BINDINGS_NULL",
    targets,scope:{targetModules:5,publicEndpoints:15,fullArities:[0,4,4,0,4,4,0,4,4,0,4,4,0,4,4],auditArguments:40,
      proposedStages:15,projectDependencies:1,acceptedProviderBuilds:0,acceptedProviderReplays:0},
    dependency:clone(old.dependency),runtime,reuseOrigin:I.reuseOrigin.pin,
    originalDependencyManifest:I.templateDependency.pin,
    sourceReview:{owner:386,status:"PENDING",receipt:null},
    nativeOwner:365,currentObjectCopyAuthority:null,currentExecutionRoute:null,currentRuntimeAuthority:null,
    executionClaim:null,run:null,budget:null,cost:null,activation:null,newObjects:null,
    historicalHostFailure:{record:old.historicalHostProbeFailure,scope:"Prior a172 preparation only; no new host probe or runtime observation"},
    allowedAxioms:clone(old.allowedAxioms),
    excludedExecutionTargets:I.restrictions.excludedExecutionTargets,
    requirements:["Owner365 binds exact current runtime and existing PrefixInverse object/trace copies.",
      "Owner365 binds matching independent386 receipts and reconciles prior charges for each exact target.",
      "One fresh isolated root, five target work directories, fifteen ordered stage templates; no launch here.",
      "No accepted provider compilation/replay, no old budget reset, no source-rank or excluded target activation."]};
  const archive={schema:"p196-five-earlier-tables-source-archive-v1",
    targets:targets.map(t=>t.module),files:[],acceptedDependencyCopies:[],
    binaryObjectsIncluded:false,archiveAcquisition:0,native:0};
  const stages=[];
  for(let i=0;i<targets.length;i++){
    const t=targets[i],raw=I.targets[i],base="targets/"+t.id,work=base+"/work",
      relative=t.module.replace(/\./g,"/");
    archive.files.push({path:work+"/"+relative+".lean",role:"selectedSource",module:t.module,pin:t.source,content:raw.source.raw});
    archive.files.push({path:base+"/audit/ImportedAudit.lean",role:"selectedAudit",module:t.module,pin:t.audit,content:raw.audit.raw});
    archive.acceptedDependencyCopies.push({module:t.module,objectDestination:work+"/P196/Agent104P620Witness/PrefixInverse.olean",
      traceDestination:work+"/P196/Agent104P620Witness/PrefixInverse.trace",object:clone(old.dependency.object),trace:clone(old.dependency.trace)});
    const r="{root}/"+base,cwd=r+"/work",object=cwd+"/"+relative+".olean";
    const common={module:t.module,cwd,environment:{LEAN_PATH:cwd,LEAN_NUM_THREADS:"1"},
      limits:null,executionClaim:null,run:null,cost:null,activation:null};
    for(const kind of ["compile","replay","audit"]){
      const evidence=oldStages.stages.find(s=>s.id===kind).evidence;
      const argv=kind==="compile"?["{compiler}","-DwarningAsError=true","-j1","-o",object,cwd+"/"+relative+".lean"]:
        kind==="replay"?["{checker}","-v",t.module]:
        ["{compiler}","-DwarningAsError=true","-j1",r+"/audit/ImportedAudit.lean"];
      stages.push({...clone(common),id:t.id+"-"+kind,targetId:t.id,kind,argv,commandEvidence:evidence,
        evidencePaths:{stdout:r+"/evidence/"+kind+".stdout",stderr:r+"/evidence/"+kind+".stderr",record:r+"/evidence/"+kind+".json"},
        ...(kind==="compile"?{expectedNewObject:object}:{}),
        ...(kind==="audit"?{requiredAxiomQueries:t.axiomQueries,expectedFullArities:t.fullArities}:{})});
    }
  }
  archive.files.push({path:"provenance/P196/Agent104P620Witness/PrefixInverse.lean",role:"acceptedSourceProvenance",module:old.dependency.module,pin:I.provider.pin,content:I.provider.content});
  const commands={schema:"p196-five-earlier-tables-fifteen-stage-commands-v1",
    status:"INACTIVE_REQUIRES_OWNER365_BINDINGS",nativeOwner:365,substitutions:{compiler:null,checker:null,root:null},
    runtimeEnvironment:oldStages.runtimeEnvironment,stages,allowedAxioms:clone(old.allowedAxioms),
    controls:{stopOnFirstFailure:true,noRetryOrReset:true,preserveRawOutputsBeforeInterpretation:true,
      acceptedDependencyCompilations:0,acceptedDependencyReplays:0,ownerMustBindPerTargetBudgets:true,
      requireExactIndependentSourcePeers:true,excludedTargetsUnchanged:true},
    activation:null,execution:null,budget:null,cost:null};
  const owner={schema:"p196-five-earlier-tables-owner-bindings-template-v1",selectedOwner:null,allowedOwners:[365],
    preparationAuthority:null,currentExecutionRoute:null,routeReceipt:null,queueReconciliation:null,
    executionTask:null,executionClaim:null,executionBudget:null,
    compilerPath:null,checkerPath:null,runtimeLibraryPath:null,runtimeCopyAuthority:null,
    runtimeManifestSHA256:runtime.runtimeManifestSHA256,runtimeExportReceiptSHA256:runtime.runtimeExportReceiptSHA256,
    dependencyObjectPath:null,dependencyTracePath:null,dependencyCopyAuthority:null,
    targets:targets.map(t=>({module:t.module,sourceGit:t.source.git_blob,auditGit:t.audit.git_blob,
      independentPeerReceipt:null,peerMatchesSelectedPair:null,priorChargeReconciliation:null,
      priorActiveSeconds:null,priorCleanupSeconds:null,executionTask:null,executionClaim:null,
      budget:null,run:null,cost:null,activation:null,currentObjects:null,executionAuthorized:false})),
    activation:null,executionAuthorized:false,oldBudgetReset:false};
  const readme="# Five PrefixInverse-only native targets\n\n"+
    "This is one inactive preparation for the five exact selected tables. It contains15 public endpoints with arities0/4/4 per module,40 audit operands, and15 proposed compile/replay/imported-audit stages.\n\n"+
    "The execution owner is365. Each target has a separate work directory, selected object path, audit path and evidence paths. Source/audit bytes are copied exactly; no proof or inverse calculator is executed by preparation.\n\n"+
    "The shared accepted PrefixInverse source/object/trace and compatible Lean4.19.0 runtime evidence are reused from the sealed a172 preparation436eea143b99deab696c2ef87f611d287934b147. No dependency discovery, host probe, binary acquisition, toolchain change, accepted provider compilation or replay occurred.\n\n"+
    "Current runtime paths, object-copy authority, execution route, claims, budgets, costs, activation and new objects are null. Independent386 source receipts remain pending. Each target's prior charges require owner reconciliation; no zero-charge assumption or old-budget reset is made.\n\n"+
    "PREPARE.py is unexecuted. After owner365 supplies current preparation authority, exact existing dependency copies, runtime identities, matching source peer receipts and charge reconciliation, it can stage a fresh isolated root and emit resolved commands. It launches no process. Native execution requires separate owner selection and controller binding.\n\n"+
    "Usage after those owner bindings exist: python PREPARE.py OWNER_BINDINGS.json /absolute/fresh/root\n\n"+
    "The archive contains only the ten selected source/audit files plus PrefixInverse source provenance. No rank-source, a172,49dd,Quartet or crop target is selected. Historical evidence is provenance, not current execution authority.\n";
  return {dependencyRaw:json(dependency),sourceArchiveRaw:json(archive),commandsRaw:json(commands),
    ownerBindingsRaw:json(owner),materializerRaw:I.materializer,readmeRaw:readme,
    construction:{builds:1,sourceEdits:0,auditEdits:0,targets:5,stages:15,native:0,hostProbes:0,materializerRuns:0}};
})
