(function Q13Prep03IndependentContract(I,B,H,G){
 const checks=[],ck=(label,c)=>checks.push({label,pass:c===true}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),T=Object.fromEntries(Object.entries(I.roles).map(([k,p])=>[k,B[p.git_blob]])),J=k=>JSON.parse(T[k]),pin=k=>I.roles[k];
 const api=J("API"),gv=Object.fromEntries(api.globals.map(x=>[x.name,x.after.value])),st=gv.STAGING,source=J("source_api"),packet=J("source_packet"),dep=J("source_dependencies"),ad=J("source_adoption"),required=J("required105"),map=J("actual_map"),desc=J("descriptor"),ev=J("evidence"),cust=J("source_custody"),plan=J("proof_plan"),runtime=J("runtime");
 ck("exact accepted625 map identity",Object.keys(map).length===625&&pin("actual_map").sha256===gv.ACCEPTED.modules_sha256);
 ck("105 required complete records",Object.keys(required.records).length===105&&required.order.length===105&&required.accepted_record_count===105&&required.pending_provider_count===0);
 ck("required actual625 authority",required.actual_input_root.git_blob==="4c4f7cf43b6241a160b932460bf96300f943fcd4"&&eq({pairs:required.actual_input.pairs,source_plan_sha256:required.actual_input.plan.sha256,intake_receipt_sha256:required.actual_input.receipt.sha256,modules_sha256:required.actual_input.map.sha256},gv.ACCEPTED)&&eq(api.input.required105,pin("required105")));
 ck("required true DFS label",required.order_kind==="TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER");
 const pos=Object.fromEntries(required.order.map((n,i)=>[n,i])),seen=new Set(),order=[],cycle=new Set();
 function visit(n){if(seen.has(n))return;ck("no accepted dependency cycle "+n,!cycle.has(n));if(cycle.has(n))throw Error("cycle");cycle.add(n);ck("exact actual dependency exists "+n,!!map[n]);for(const c of map[n].imports)if(c.startsWith("P196."))visit(c);cycle.delete(n);seen.add(n);order.push(n);}
 for(const n of gv.TARGET_ORDER)for(const c of gv.TARGET_BINDINGS[n].imports)visit(c);
 ck("exact actual DFS closure105",order.length===105&&eq(order,required.order)&&eq([...seen].sort(),Object.keys(required.records).sort()));
 for(const[n,r]of Object.entries(required.records)){ck("complete actual625 record equality "+n,eq(r,map[n]));
  for(const child of r.imports)if(child.startsWith("P196."))ck("dependency before consumer "+child+" -> "+n,Number.isInteger(pos[child])&&pos[child]<pos[n]);
 }
 ck("source dependency inventory selects same order",eq(dep.accepted_order,order)&&eq(dep.logical_order,[...order,...gv.TARGET_ORDER])&&dep.pending_imports.length===0);
 ck("source target not accepted already",gv.TARGET_ORDER.every(n=>!Object.hasOwn(map,n))&&gv.TARGET_ORDER.length===1);
 const target=gv.TARGET_BINDINGS[gv.TARGET_ORDER[0]],sourcePin=G.textPin(T.source);
 ck("source pin equal all current authorities",eq(sourcePin,source.source)&&eq(sourcePin,packet.source)&&eq(sourcePin,ad.source)&&eq(sourcePin,api.source.source)&&sourcePin.sha256===target.sha256&&sourcePin.bytes===target.bytes);
 ck("source imports exact",eq([...T.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports)&&eq(source.imports,target.imports));
 ck("source options exact",eq(T.source.match(/^set_option .+$/gm),target.options)&&eq(source.options,target.options));
 const publics=source.own_declarations.filter(x=>x.kind==="theorem"&&!x.private).map(x=>({name:x.name,header:x.header}));
 ck("two complete public endpoint headers",publics.length===2&&eq(publics,ad.exact_public_types.map(x=>({name:x.name,header:x.header})))&&eq(publics,packet.exact_public_types.map(x=>({name:x.name,header:x.header}))));
 for(const p of publics)ck("literal full public type in source "+p.name,T.source.split(p.header).length===2);
 ck("descriptor exact complete public types",eq(desc.targets[0].intended_types.map(x=>({name:x.endpoint,header:x.source_header})),publics.map((x,i)=>({name:target.endpoints[i],header:x.header}))));
 ck("uncompiled source status",source.compile_executed===false&&source.new_accepted_theorems===0&&packet.source_freeze===null&&packet.source_object===null&&packet.native_result===null&&packet.new_kernel_credit===0);
 const ns=[...T.source.matchAll(/^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),ends=[...T.source.matchAll(/^\s*end\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 let active=null,closed=false,prints=[];ck("single exact endpoint namespace",ns.length===1&&eq(ns,ends));
 for(const line of T.source.split("\n")){let m;if(m=/^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line)){ck("one active namespace",active===null);active=m[1];}else if(m=/^\s*end\s+([A-Za-z0-9_.]+)\s*$/.exec(line)){ck("exact namespace close",active===m[1]);active=null;closed=true;}else if(m=/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line)){ck("scoped qualified endpoint print",active===ns[0]||(active===null&&closed&&m[1].includes(".")));const n=m[1].includes(".")?m[1]:active+"."+m[1];ck("exact namespace and one endpoint component",n.startsWith(ns[0]+".")&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(n.slice(ns[0].length+1)));prints.push(n);}else if(/^\s*#print\b/.test(line))ck("unsupported print rejected",false);}
 ck("actual source endpoint model exact order",active===null&&eq(prints,target.endpoints)&&new Set(prints).size===2);
 ck("no admitted or unsafe source token",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(T.source));
 const docs={},docPins={};
 ck("current evidence exact schema",ev.schema==="p196.e8-thirteen-late-carry-source02.preparation-review-evidence.v1"&&ev.status==="FULL_CURRENT_SOURCE_AUTHOR_AND_INDEPENDENT_ROOT_REPAIR_REVIEW_BOUND_UNCOMPILED");
 ck("fifteen exact current evidence documents",eq(Object.keys(ev.documents).sort(),["adoption","root_checks","root_verifier","root_inputs","reviewer_correction","author","manifest","readbacks","author_static_checks","author_canonical_checks","author_representation_checks","source_handoff","source_inverse","historical_source_evidence","historical_source_genuine"].sort()));
 for(const[k,x]of Object.entries(ev.documents)){ck("full evidence ordinary identity "+k,eq(G.textPin(x.text),x.pin)&&eq(Object.keys(x).sort(),["pin","text"]));docPins[k]=x.pin;if(k!=="root_verifier")docs[k]=JSON.parse(x.text);}
 ck("current source review is exact combined root adoption",eq(docs.adoption,ad)&&ad.schema==="P196_ROOT184_Q13_SOURCE02_GENUINE_ROOT_ADOPTION_V1"&&ad.status==="PASS_NARROW_SOURCE_REPAIR_UNCOMPILED_PREPARATION_AUTHORIZED");
 ck("JavaScript root verifier preserved as text",ev.documents.root_verifier.text.startsWith("(function")&&T.current_guard.includes('if key != "root_verifier":'));
 for(const[k,dk]of[["checks","root_checks"],["verifier","root_verifier"],["inputs","root_inputs"],["reviewer_only_correction","reviewer_correction"],["author_handoff","source_handoff"],["source_inverse","source_inverse"],["full_author_manifest","manifest"]])ck("current root pin "+k,eq(ad[k],docPins[dk]));
 for(const[k,role]of[["complete_API","source_api"],["dependencies","source_dependencies"],["required105","required105"],["full_author_custody","source_custody"]])ck("root exact selected source dependency "+k,eq(ad[k],pin(role)));
 ck("current independent201 checks exactly retained",docs.root_checks.passed===201&&docs.root_checks.failed===0&&docs.root_checks.checks.length===201&&docs.root_checks.checks.every(x=>x.pass===true)&&ad.independent_checks===201&&ad.independent_failed===0&&docs.root_checks.finite_enumerations===0&&docs.root_checks.accepted_proof_executions===0);
 const author=docs.author,manifest=docs.manifest,readbacks=docs.readbacks;
 for(const[k,n,field]of[["author_static_checks",1242,"static"],["author_canonical_checks",891,"canonical"],["author_representation_checks",1632,"metadata_representation"]])ck("exact source author checks retained "+k,docs[k].passed===n&&docs[k].failed===0&&docs[k].checks.length===n&&docs[k].checks.every(x=>x.status==="PASS")&&eq(author[field].checks,docPins[k]));
 ck("source-author source and type metadata current",eq(author.source,sourcePin)&&eq(author.API,pin("source_api"))&&eq(author.packet,pin("source_packet"))&&eq(author.dependencies,pin("source_dependencies"))&&eq(author.required105,pin("required105")));
 ck("source author complete custody candidate",eq(author.candidate,ad.candidate)&&eq(author.candidate,cust.candidate)&&eq(author.candidate,manifest.candidate));
 ck("source69-body custody complete",cust.full_ordinary_files===69&&manifest.files.length===69&&readbacks.files.length===69&&cust.full_ordinary_bytes===5547288&&manifest.total_bytes===5547288&&readbacks.passed===207&&readbacks.failed===0);
 for(const r of readbacks.files)ck("source-author complete reported identity "+(r.path||r.role||r.expected?.git_blob),eq(r.expected,r.observed)&&r.git_blob_equal===true&&r.sha256_equal===true&&r.bytes_equal===true&&r.complete_UTF8===true);
 for(const[k,role]of[["API","source_api"],["dependencies","source_dependencies"],["packet","source_packet"]])ck("source custody selected "+k,eq(cust[k],pin(role)));
 for(const[k,dk]of[["author","author"],["manifest","manifest"],["readbacks","readbacks"]])ck("source custody full document "+k,eq(cust[k],docPins[dk]));
 ck("source custody truthful historical pending peer",cust.independent_source_review===null&&cust.source_compiled===false&&cust.source_freeze===null&&cust.source_object===null&&ad.actual_freeze===null&&ad.actual_native===null&&ad.new_kernel_credit===0);
 const hist=docs.historical_source_evidence,hd={};
 for(const[k,x]of Object.entries(hist.documents)){ck("full historical evidence body "+k,eq(G.textPin(x.text),x.pin));hd[k]=JSON.parse(x.text);}
 ck("historical544 source authority remains separately qualified",hist.independent_checks===544&&eq(hist.source,docs.source_inverse.before)&&eq(hist.review,docPins.historical_source_genuine)&&eq(hist.source,packet.prior_source_authority.source));
 ck("current source exact two-edit repair authority",docs.source_inverse.group_count===2&&docs.source_inverse.groups.length===2&&eq(docs.source_inverse.after,sourcePin)&&docs.source_inverse.full_forward_equal&&docs.source_inverse.full_reverse_equal);
 ck("historical interface remains same full public types",eq(hd.root_interface.public_headers.map(x=>({name:x.name,header:x.header+":="})),publics));
 ck("historical interface actual dependency order preserved",eq(hd.root_interface.accepted_dependency_topological_order,required.order));
 ck("source descriptor true scope and no pending supplier",desc.scope.target_count===1&&desc.scope.endpoint_count===2&&desc.scope.union_dependency_count===105&&desc.scope.pending_external_source_dependencies.length===0&&desc.actual_source_freeze===null&&desc.native_result===null);
 const roleByStage={closed_source_descriptor:"descriptor",source_packet:"source_packet",source_api:"source_api",source_dependencies:"source_dependencies",source_review:"source_adoption",source_checks:"evidence",source_author_custody:"source_custody",complete105_binding:"required105"};
 for(const[k,r]of Object.entries(roleByStage)){const v=st[k];ck("current stage document full tuple "+k,v.git_blob===pin(r).git_blob&&v.sha256===pin(r).sha256&&v.bytes===pin(r).bytes);}
 for(const[k,dk]of[["source_author_manifest","manifest"],["source_author_handoff","source_handoff"],["source_root_adoption","adoption"]])ck("descriptor exact source evidence "+k,eq(desc[k],docPins[dk]));

 const bfn=api.functions.find(x=>x.name==="validate_primitive_plan"),anchor='    admission, parent_admission, sixth_proof, carry_proof, tail_proof, bindings =';
 ck("accepted suffix anchor present",bfn.before.text.includes(anchor)&&bfn.after.text.includes(anchor));ck("entire accepted input and provider suffix exact",bfn.before.text.slice(bfn.before.text.indexOf(anchor))===bfn.after.text.slice(bfn.after.text.indexOf(anchor)));
 ck("all105 required source-only scope explicitly enforced",bfn.after.text.includes('accepted[name] == record')&&bfn.after.text.includes('len(accepted) == 625')&&bfn.after.text.includes('len(seen) == 105')&&bfn.after.text.includes('positions[child] < positions[module]'));
 const ordinaryByTuple=new Map([...Object.values(I.roles),...I.primary.map(x=>x.pin)].map(p=>[p.sha256+":"+p.bytes,p]));
 for(const x of gv.BUNDLE_BINDINGS){const p=ordinaryByTuple.get(x.sha256+":"+x.bytes);ck("bundle member complete pinned body "+x.path,!!p&&typeof B[p.git_blob]==="string");}
 ck("root exclusively owns future activation",ad.Root_owns_first_activation===true&&J("contract").root_exclusive!==false&&api.actions.runtime===0&&api.actions.ref===0);

 const bh=JSON.parse(B["52bdd718e03a373e47fc2c4c0a5a5f9315de2668"]),ba=JSON.parse(B["45d7196a96b09a3d560f0e49c4860dc5bd3e019d"]),bs=JSON.parse(B["e3243614dcd582f695f16b6427f134227f62255a"]);
 ck("successful baseline candidate bound by complete author and root",bh.candidate.commit==="4ef562956ea8c8f711e488dd5251344f9f68cca0"&&ba.candidate.commit===bh.candidate.commit&&ba.failed===0&&ba.passed===1096);
 for(const role of ["driver","workflow","outer","proof_plan","static","descriptor"])ck("full executed baseline selected "+role,eq(bh.controls[role],pin("baseline_"+role)));
 ck("executed baseline actual frozen plan confirms runtime completion",eq(bs.actual_source.plan,pin("baseline_proof_plan"))&&bs.originals.prefix==="reports/research/EightThirteenLateCarrySixth625Source02/52359914395"&&bs.actual_source.LOCAL_branch==="e8-native-source/e8-thirteen-late-carry-sixth625-02"&&eq(bs.preparation_root_review,api.baseline.root_adoption));
 ck("baseline source-admission no compiler credit",bs.compiled===false&&bs.native_acceptance===null&&bs.new_kernel_credit===0);
 return{schema:"p196.q13.prepare03.independent-source-contract.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:{source_math_and_source201_checks_reused_not_reexecuted:true,actual_python_or_Lean_execution:0,actual625_records:625,required105_full_records:105,new_kernel_credit:0,source_freeze:null}};
})
