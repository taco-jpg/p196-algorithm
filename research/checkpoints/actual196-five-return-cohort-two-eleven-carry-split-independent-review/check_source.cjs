"use strict";
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}

function declarationBody(s,n){
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];const i=ds.findIndex(d=>d[1]===n);if(i<0)throw Error(n);
 let end=i+1<ds.length?ds[i+1].index:s.length;let b=s.slice(ds[i].index,end);
 b=b.split(/^#print axioms/m)[0].split(/^end /m)[0];
 b=b.replace(/\n\/--[\s\S]*?-\/\s*$/,"");return b.trimEnd();
}

function run(inputs,H){
 const checks=[];function C(scope,name,ok,details){checks.push({scope,name,ok:!!ok,...(details===undefined?{}:{details})});}
 function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;} const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),refs=Object.fromEntries(inputs.references.map(r=>[r.id,r]));
 const R=id=>{if(!refs[id])throw Error("Missing complete input "+id);return refs[id];};
 const S=id=>R(id).content,J=id=>JSON.parse(S(id));
 C("common","29 whole ordinary references",inputs.references.length===29);
 for(const r of inputs.references)C("common","exact complete reference "+r.id,r.complete===true&&eq(H(r.content),r.hash)&&/^[0-9a-f]{40}$/.test(r.ref));
 const inv=J("r005"),delta=J("r004"),binding=J("r026"),meta=inputs.actual_metadata,manifest=J("r029");
 C("common","core da31 identity",meta.core_commit.sha==="da31eb5af689e2f2bb5d7b8b3c8467bc386f7abe"&&meta.core_commit.tree.sha===binding.source_tree);
 C("common","actual sole approved parent",meta.core_commit.parents.length===1&&meta.core_commit.parents[0].sha===delta.approved_inactive_parent&&meta.core_parent.sha===delta.approved_inactive_parent&&meta.core_parent.tree.sha===delta.parent_tree);
 C("common","actual author lineage",meta.author_docs.sha==="bb55e5580a924396e91f34fe413aa306c25be424"&&meta.author_docs.parents.length===1&&meta.author_docs.parents[0].sha===meta.core_commit.sha&&meta.author_final.sha==="8e62124c1efae6bbebb8f6c216996ca16dcccb7a"&&meta.author_final.parents.length===1&&meta.author_final.parents[0].sha===meta.author_docs.sha);
 C("common","exact core subtree",meta.core_path_proof.commit.sha===meta.core_commit.sha&&meta.core_path_proof.leaf.sha===binding.source_subtree);
 C("common","author subtree whole binding",meta.author_path_proof.commit.sha===meta.author_final.sha&&meta.author_path_proof.leaf.sha==="a0d8f172d36fc6db8b84b05fd1c7127201e44ddf");
 C("common","seven ordinary additions only",meta.core_diff.length===7&&meta.core_diff.every(d=>d.status==="ADD"&&d.path.startsWith(manifest.prefix+"/")));
 C("common","exact five-source twelve-endpoint inventory",inv.modules.length===5&&inv.modules.reduce((n,m)=>n+m.endpoint_count,0)===12&&delta.scope.modules===5&&delta.scope.endpoints===12&&binding.scope.activation_ready===false);
 C("common","exact three changed modules",eq(inv.modules.filter(m=>m.changed).map(m=>m.id),["Task44","Task52","low00"])&&delta.frames.length===3);
 C("common","unchanged modules retained",eq(inv.modules.filter(m=>!m.changed).map(m=>m.id),["Task49","lowFourth"]));
 const donor=S("r023"),donorBody=declarationBody(donor,"two_eleven_growing_second_scalar");
 C("common","exact already-reviewed donor private body",eq(H(donorBody),delta.measured_repair_donor.private_block_pin)&&delta.frames.every(f=>f.after===donorBody));
 const dg=J("r024");
 C("common","actual donor source review retained without replay",dg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dg.reviewed_commit===R("r023").ref&&dg.source.git_blob===R("r023").hash.git_blob&&dg.native_acceptance===false);
 C("common","donor reviewer participation is visible",/v1_minimal_review|Serotine425/.test(dg.reviewer));
 const expectedNew="  have haCases : a = 0 ∨ a = 1 := by omega\n  rcases haCases with rfl | rfl\n  all_goals constructor <;> omega";
 C("common","repair is exact existing-carry binary split",delta.frames.every(f=>f.after.endsWith(expectedNew)&&f.before.endsWith("  constructor <;> omega")&&f.count===1&&f.byte_delta===87));
 C("common","existing scalar statement unchanged",delta.frames.every(f=>f.before.slice(0,f.before.indexOf(":="))===f.after.slice(0,f.after.indexOf(":="))&&f.after.includes("x = 18 ∧ a = 1")));
 const results={},groups=manifest.groups.modules;

 for(const m of inv.modules){
  const scope=m.id,g=groups[scope],old=R(g.original_source),cur=R(g.current_source||g.original_source),aud=R(g.original_audit),prior=J(g.prior_genuine),bound=binding.source_bindings.find(x=>x.id===scope);
  const s=cur.content,oldS=old.content,a=aud.content,x=extractNative119(s,a,m.module),oldX=extractNative119(oldS,a,m.module);
  const names=[...s.matchAll(/^(?:(private) )?(?:theorem|def|abbrev) (\w+)/gm)].map(z=>({name:z[2],private:!!z[1]}));
  const oldNames=[...oldS.matchAll(/^(?:(private) )?(?:theorem|def|abbrev) (\w+)/gm)].map(z=>({name:z[2],private:!!z[1]}));
  C(scope,"complete public endpoint inventory",eq(x.public_names,m.endpoints)&&x.example_count===m.endpoint_count);
  C(scope,"same complete declaration names and visibility",eq(names,oldNames));
  C(scope,"actual source path and full pin",bound.source.commit===cur.ref&&bound.source.path===cur.path&&["bytes","sha256","git_blob"].every(k=>bound.source[k]===cur.hash[k]));
  C(scope,"original audit path and full pin",bound.audit.commit===aud.ref&&bound.audit.path===aud.path&&["bytes","sha256","git_blob"].every(k=>bound.audit[k]===aud.hash[k]));
  C(scope,"current source and original audit aliases are strings",bound.source_origin===cur.ref&&bound.audit_origin===aud.ref&&typeof bound.source_origin==="string"&&typeof bound.audit_origin==="string");
  C(scope,"prior whole-module review is genuine source-only",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false&&prior.checks_failed===0&&prior.checks_passed>0);
  C(scope,"prior review binds complete actual original source",prior.reviewed_commit===old.ref&&prior.source.commit===old.ref&&prior.source.path===old.path&&["bytes","sha256","git_blob"].every(k=>prior.source[k]===old.hash[k]));
  C(scope,"prior review binds same original audit",prior.audit.commit===aud.ref&&prior.audit.path===aud.path&&["bytes","sha256","git_blob"].every(k=>prior.audit[k]===aud.hash[k]));
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
    C(scope,"current inventory "+key+" exact",eq(x[key],m[key]));
    C(scope,"full inherited review "+key+" exact",eq(x[key],prior[key])&&eq(x[key],oldX[key]));
  }
  C(scope,"every header remains literal",names.every(z=>{const n=declarationBody(s,z.name),o=declarationBody(oldS,z.name);return n.slice(0,n.indexOf(":="))===o.slice(0,o.indexOf(":="));}));
  const imports=[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)$/gm)].map(z=>z[1]);
  C(scope,"exact unchanged Lean imports",eq(imports,m.imports)&&eq(imports,[...oldS.matchAll(/^import\s+([A-Za-z0-9_.]+)$/gm)].map(z=>z[1])));
  const prints=t=>[...t.matchAll(/^#print axioms .+$/gm)].map(z=>z[0]);
  C(scope,"all source and audit print commands unchanged",eq(prints(s),prints(oldS))&&eq(prints(s),m.source_axiom_commands)&&eq(prints(a),m.audit_axiom_commands));
  C(scope,"no unsupported tactic or proof placeholder added",!/\b(?:sorry|admit|native_decide|by_contra|norm_num)\b/.test(s)&&!/^\s*(?:axiom|constant|opaque)\s/m.test(s));
  for(const n of x.public_names){
   C(scope,"complete source/audit type "+n,x.raw_public_types[n]===x.raw_expanded_types[n]);
   C(scope,"exact imported caller vector "+n,eq(x.argument_order[n],m.argument_order[n])&&eq(x.argument_order[n],prior.argument_order[n])&&x.explicit_argument_counts[n]===m.explicit_argument_counts[n]&&x.explicit_argument_counts[n]===prior.explicit_argument_counts[n]&&x.calls[n].endpoint===n&&eq(x.calls[n].args,x.argument_order[n]));
   C(scope,"full public proof remains literal "+n,declarationBody(s,n.split(".").at(-1))===declarationBody(oldS,n.split(".").at(-1)));
  }
  const changed=names.filter(z=>declarationBody(s,z.name)!==declarationBody(oldS,z.name)).map(z=>z.name);
  if(m.changed){
    const f=delta.frames.find(z=>z.id===scope);
    C(scope,"unique exact forward and inverse private frame",oldS.split(f.before).length-1===1&&s.split(f.after).length-1===1&&oldS.replace(f.before,f.after)===s&&s.replace(f.after,f.before)===oldS&&cur.hash.bytes-old.hash.bytes===87);
    C(scope,"one changed private declaration only",eq(changed,["two_eleven_growing_second_scalar"])&&declarationBody(s,changed[0])===donorBody);
    for(const n of names.filter(z=>z.name!=="two_eleven_growing_second_scalar"))
      C(scope,"entire inherited declaration literal "+n.name,declarationBody(s,n.name)===declarationBody(oldS,n.name));
    C(scope,"unchanged generic scalar caller",s.includes("two_eleven_growing_second_scalar (p 1) a b hx1 ha1 hb1 hback1 he1")&&declarationBody(s,"two_eleven_small_third_forces_nongrowing")===declarationBody(oldS,"two_eleven_small_third_forces_nongrowing"));
    C(scope,"current bound genuine remains pending until this review",bound.current_genuine===null&&bound.current_genuine_status==="CURRENT_DELTA_GENUINE_PENDING");
  }else{
    C(scope,"unmodified source retains original authority",s===oldS&&bound.source_origin===m.original_source.commit&&!s.includes("private theorem two_eleven_growing_second_scalar"));
    C(scope,"existing genuine authority retained",eq(bound.current_genuine,m.prior_genuine)&&changed.length===0);
  }
  results[scope]={module:m.module,changed:m.changed,source:{commit:cur.ref,path:cur.path,...cur.hash},audit:{commit:aud.ref,path:aud.path,...aud.hash},declarations:names.length,private_declarations:names.filter(z=>z.private).length,public_declarations:x.public_names.length,changed_declarations:changed,whole_unchanged_declarations:names.length-changed.length,raw_type_bytes:Object.fromEntries(x.public_names.map(n=>[n,H(x.raw_public_types[n]).bytes])),raw_type_characters:Object.fromEntries(x.public_names.map(n=>[n,x.raw_public_types[n].length])),full_type_bytes:Object.fromEntries(x.public_names.map(n=>[n,H(x.full_public_types[n]).bytes])),argument_counts:x.explicit_argument_counts,prior_review:{commit:R(g.prior_genuine).ref,path:R(g.prior_genuine).path,...R(g.prior_genuine).hash},prior_reviewer:prior.reviewer,prior_checks_attributed:prior.checks_passed,current_extracted:x};
 }

 for(const p of meta.path_proofs){
   const r=R(p.id);
   C("common","actual Git origin leaf "+p.id,p.commit.sha===r.ref&&p.chain[0].sha===p.commit.tree.sha&&p.chain.at(-1).path+"/"+p.leaf.path===r.path&&p.leaf.mode==="100644"&&p.leaf.type==="blob"&&p.leaf.sha===r.hash.git_blob&&p.leaf.size===r.hash.bytes);
 }
 C("common","all twelve required actual origin proofs",eq(meta.path_proofs.map(p=>p.id),["r001","r002","r003","r008","r009","r010","r014","r015","r016","r020","r021","r022"]));
 const union=J("r025"),providers=union.providers,baseNames=providers.map(p=>p.module),available=new Set(baseNames);
 C("dependency","exact selected124 metadata only",union.provider_count===124&&providers.length===124&&available.size===124&&eq(H(S("r025")),binding.dependency_closure.union_pin));
 C("dependency","new sources are not existing providers",inv.order.every(n=>!available.has(n)));
 C("dependency","complete selected module order",eq(inv.order,inv.modules.map(m=>m.module))&&eq(inv.order,binding.dependency_closure.new_order));
 let newEdges=0;
 for(const m of inv.modules){
  const missing=m.imports.filter(n=>!available.has(n));const declared=binding.dependency_closure.new_module_imports.find(z=>z.module===m.module);
  C("dependency","all actual imports available for "+m.id,missing.length===0&&eq(declared.imports,m.imports)&&eq(declared.missing,[]));
  newEdges+=m.imports.filter(n=>n.startsWith("P196.")).length;available.add(m.module);
 }
 const baseEdges=providers.reduce((n,p)=>n+p.imports.filter(x=>x.startsWith("P196.")&&baseNames.includes(x)).length,0);
 C("dependency","exact129 nodes and251 P196 edges",available.size===129&&baseEdges===236&&newEdges===15&&binding.dependency_closure.total_edges===251&&binding.dependency_closure.total_modules===129);
 for(const n of ["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]){
   const p=providers.find(x=>x.module===n),expected=JSON.parse(S("r010")).dependencies.accepted_source_bindings.find(x=>x.path.endsWith(n.split(".").slice(1).join("/")+".lean"));
   C("dependency","accepted immediate source identity "+n,!!p&&!!expected&&p.source.bytes===expected.bytes&&p.source.sha256===expected.sha256&&typeof p.accepted_key==="string"&&p.accepted_key.length===64);
 }
 C("dependency","all imported candidate public contracts unchanged",inv.modules.every(m=>{const x=results[m.id].current_extracted,old=J(groups[m.id].prior_genuine);return eq(x.full_public_types,old.full_public_types)&&eq(x.raw_public_types,old.raw_public_types);}));
 C("common","complete strict origin and type adapter retained",S("r027").includes('all(value == expected_commit for value in values)')&&S("r027").includes('entry["path"] == target[role + "_origin_path"]')&&S("r027").includes('type(reviewed["explicit_imported_types"]) is int'));
 const author=J("r028");
 C("common","author476 remains attributed separately",author.checks_passed===476&&author.checks_failed===0&&manifest.reference_count===25&&manifest.reference_bytes===1429179);
 const byScope={};
 for(const ch of checks){const v=byScope[ch.scope]||(byScope[ch.scope]={passed:0,failed:0});v[ch.ok?"passed":"failed"]++;}
 const failures=checks.filter(ch=>!ch.ok);
 return {schema:"p196-current-private-repair-independent-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,by_scope:byScope,modules:results,unique_current_checks:checks.length,author_checks_attributed_only:476,old_scalar_suites_executed:0,author_checkers_executed:0,native_execution:false,original_requests:0,archive_requests:0,opaque_reads:0};
}
module.exports={run,extractNative119,declarationBody};
