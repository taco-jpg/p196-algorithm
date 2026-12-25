function checkFinite3(x,U,G) {
 const out=[],check=(n,v)=>{out.push({name:n,passed:!!v});if(!v)throw Error(n);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 function spans(s,re){const m=[...s.matchAll(re)];return Object.fromEntries(m.map((a,i)=>[a[1],s.slice(a.index,i+1<m.length?m[i+1].index:s.length)]));}
 function apply(s,ps,reverse){for(const p of reverse?[...ps].reverse():ps){const a=reverse?p.new:p.old,b=reverse?p.old:p.new;check((reverse?"inverse ":"forward ")+p.label,s.slice(p.sequential_offset,p.sequential_offset+a.length)===a);s=s.slice(0,p.sequential_offset)+b+s.slice(p.sequential_offset+a.length);}return s;}
 const b=x.baseController,c=x.current,n=c.controller;
 check("whole controller forward",apply(b,c.patches,false)===n);check("whole controller inverse",apply(n,c.patches,true)===b);
 check("whole workflow forward",apply(x.baseWorkflow,c.workflowPatches,false)===c.workflow);check("whole workflow inverse",apply(c.workflow,c.workflowPatches,true)===x.baseWorkflow);
 check("23/3 literal changes",c.patches.length===23&&c.workflowPatches.length===3);
 const bs=spans(b,/^(?:def|class) (\w+)/gm),ns=spans(n,/^(?:def|class) (\w+)/gm),changed=["load_scope","bind_control_review","preflight","NativeGate","collect"];
 check("same26 top-level spans",Object.keys(bs).length===26&&eq(Object.keys(bs),Object.keys(ns)));
 for(const k in bs)if(!changed.includes(k))check("unchanged "+k,bs[k]===ns[k]);
 const bm=spans(bs.NativeGate,/^    def (\w+)/gm),nm=spans(ns.NativeGate,/^    def (\w+)/gm);
 check("same7 NativeGate methods",Object.keys(bm).length===7&&eq(Object.keys(bm),Object.keys(nm)));
 for(const k in bm)if(k!=="execute")check("unchanged native "+k,bm[k]===nm[k]);
 check("execute only two count literals",bm.execute.replace("assert len(self.receipts)==6 and len(self.accepted)==2","assert len(self.receipts)==9 and len(self.accepted)==3").replace('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6,','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,')===nm.execute);
 const start='        reviewed=json.loads(review_bytes(target["original_source_review"]))',end='    for name in CONTROL_FILES:',rb=s=>s.slice(s.indexOf(start),s.indexOf(end,s.indexOf(start)));
 check("same generic review parser except index2",rb(b).replace("assert index in (0,1)","assert index in (0,1,2)")===rb(n));
 const s=c.scope,p=c.project;
 check("unfrozen nulls",s.status==="UNFROZEN"&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 check("scope3/3/9/7",s.new_module_count===3&&s.new_endpoint_count===3&&s.new_native_stages===9&&s.old_module_count===7);
 check("original7 entries exact",eq(p.old_modules,x.baseProject.old_modules));
 for(const v of p.old_modules)check("old edge "+v.module,eq(p.project_edges[v.module],x.baseProject.project_edges[v.module]));
 check("all old context unused",eq(p.retained_unused_context_modules,p.old_modules.map(v=>v.module)));
 check("scalar absent",!n.includes("OuterSevenFourNineFifthPredecessorArithmetic")&&!n.includes("reviews/Scalar.COMBINED_REVIEW.json"));
 check("Std direct-dependency branch exact",bm.direct_dependencies===nm.direct_dependencies);
 for(const literal of ['CAP=8*1024**3','BUDGET=1200','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','"old_source_object_files_unchanged":14'])check(literal,b.includes(literal)&&n.includes(literal));

 for(let i=0;i<3;i++){
  const row=x.rows[i],t=s.targets[i],f=x.inputs["source"+row.n],a=x.inputs["audit"+row.n],rr=x.inputs["review"+row.n],r=JSON.parse(rr.content);
  check("Std import "+row.n,eq([...f.content.matchAll(/^import (.+)$/gm)].map(v=>v[1]),["Std"]));
  check("audit import "+row.n,eq([...a.content.matchAll(/^import (.+)$/gm)].map(v=>v[1]),[t.module]));
  for(const [role,v] of [["source",f],["audit",a]]){const q=pin(v.content),e=r[role];check("target "+role+row.n,q.bytes===t[role+"_bytes"]&&q.sha256===t[role+"_sha256"]&&q.git_blob===t[role+"_git_blob"]);check("review "+role+row.n,e.commit===v.ref&&e.path===v.path&&e.bytes===q.bytes&&e.sha256===q.sha256&&e.git_blob_sha1===q.git_blob);}
  check("review pin "+row.n,pin(rr.content).sha256===t.original_source_review.sha256&&pin(rr.content).git_blob===t.original_source_review.git_blob&&rr.ref===t.original_source_review.commit&&rr.path===t.original_source_review.path);
  check("review status "+row.n,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check("review identity "+row.n,r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  const pm=[...f.content.matchAll(/^theorem (\w+)\b/gm)],am=[...a.content.matchAll(/^example\b/gm)];
  check("one fulltype each "+row.n,pm.length===1&&am.length===1);
  const type=(v,m)=>v.slice(m.index+m[0].length,v.indexOf(":=",m.index+m[0].length)).trim(),ft=type(f.content,pm[0]),at=type(a.content,am[0]),ep=t.endpoints[0];
  check("fulltypes "+row.n,ft===at&&ft===c.inventory.types[i].full_public_type&&at===c.inventory.types[i].full_expanded_type&&ft===r.full_public_types[ep]&&at===r.full_expanded_types[ep]);
  for(const [role,v] of [["source",f],["audit",a]])check("qualified query "+role+row.n,eq([...v.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 }
 return{schema:"p196-finite-three-preparation-static-checks-v1",status:"AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",checks_passed:out.length,checks_failed:0,checks:out,controller_changes:23,workflow_changes:3,unchanged_top_level_spans:21,unchanged_native_methods:6,native_calls:0,python_executed:false,source_reproofs:0,original_payload_accesses:0,original_validator_invocations:0};
}
