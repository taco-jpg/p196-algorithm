
return function verifyCurrent31Actual(H, input) {
 const checks=[], pairs=[], normalizedTrees={};
 function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 const canonical=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canonical(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canonical(v[k]))]))):v);
 const same=(a,b)=>canonical(a)===canonical(b);
 const pEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const rawTree=new Function(input.tree_hash_source)();
 const expected={commit:"c5ec8bd05b4a6e7d971ded0dab23b318497a03be",tree:"74967c290148aaa9e398a4796d97e729f3a891e2",parent:"1f1939907a2da3fd91bcda1b6eea56559753484d",branch:"maintenance/subject-migration-final11-fixtures301"};
 const expectedPaths=[".github/workflows/infrastructure-probe.yml","control/run.py","control/publish.py","control/manifest.json","control/subjects.json","control/Root-SOURCE.json","control/Root-INPUT.json","control/Root-AUTHORITY.json"];
 check("exact eight whole leaf paths",same(Object.keys(input.leaves).sort(),expectedPaths.slice().sort()));
 for(const [path,row] of Object.entries(input.leaves)){
  check("whole leaf three hashes "+path,pEq(H.pin(row.raw),row.pin));
  check("Root actual leaf joins "+path,pEq(row.pin,input.Root_leaf_pins[path]));
 }
 const c=JSON.parse(input.commit.raw);
 check("exact actual commit",c.sha===expected.commit);
 check("exact actual tree",c.tree.sha===expected.tree);
 check("exact sole parent",same(c.parents.map(x=>x.sha),[expected.parent]));
 check("unsigned complete API commit representation",c.verification.reason==="unsigned"&&c.verification.signature===null&&c.verification.payload===null);
 const stamp=x=>x.name+" <"+x.email+"> "+Date.parse(x.date)/1000+" +0000";
 const body="tree "+c.tree.sha+"\n"+c.parents.map(x=>"parent "+x.sha+"\n").join("")+"author "+stamp(c.author)+"\ncommitter "+stamp(c.committer)+"\n\n"+c.message;
 const candidates=[body,body+"\n"].filter(s=>H.sha1(H.utf8("commit "+H.utf8(s).length+"\0"+s))===expected.commit);
 check("complete commit provider has bounded exact selected fields",typeof c.message==="string"&&c.message.length>0&&c.parents.length===1&&typeof c.author.name==="string"&&typeof c.committer.name==="string");
 for(const [path,row] of Object.entries(input.trees)){
  const d=JSON.parse(row.raw);
  check("complete nonrecursive tree "+path,d.truncated===false);
  check("whole raw tree hash "+path,rawTree(H,d.tree)===d.sha);
  normalizedTrees[path]={sha:d.sha,entries:d.tree.map(({path,mode,type,sha})=>({path,mode,type,sha}))};
  check("Root raw-tree expectation "+path,normalizedTrees[path].sha===input.Root_trees[path].sha&&same(normalizedTrees[path].entries.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),input.Root_trees[path].entries.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)));
 }
 check("exact four raw directories",same(Object.keys(normalizedTrees).sort(),["",".github",".github/workflows","control"].sort()));
 check("fresh root target",normalizedTrees[""].sha===expected.tree);
 const leaves=[];
 for(const [path,t] of Object.entries(normalizedTrees)) for(const e of t.entries){
  const full=path?path+"/"+e.path:e.path;
  if(e.type==="tree"){check("directory linkage "+full,e.mode==="040000"&&normalizedTrees[full]?.sha===e.sha);}
  else {check("regular leaf "+full,e.type==="blob"&&e.mode==="100644");leaves.push(full);check("fresh exact leaf linkage "+full,input.leaves[full]?.pin.git_blob===e.sha);}
 }
 check("complete leaf projection",same(leaves.sort(),expectedPaths.slice().sort()));
 const sourceMap={"control/run.py":"controller/run.py","control/publish.py":"controller/publish.py","control/manifest.json":"controller/manifest.json","control/subjects.json":"controller/subjects.json"};
 for(const [path,role] of Object.entries(sourceMap))check("unchanged accepted source "+role,pEq(input.leaves[path].pin,input.accepted_pins[role]));
 const manifestRaw=input.leaves["control/manifest.json"].raw, m=JSON.parse(manifestRaw);
 check("runtime canonical manifest bytes",manifestRaw===canonical(m)+"\n");
 check("manifest current scope",m.repository==="taco-jpg/p196-algorithm"&&m.branch===expected.branch&&m.controller_parent===expected.parent&&same(m.ownership,{assembly:29,transport:31,organization:35}));
 check("manifest controller paths",same(m.controller_files,expectedPaths));
 check("manifest mechanism bindings",pEq(m.runner,input.leaves["control/run.py"].pin)&&pEq(m.publisher,input.leaves["control/publish.py"].pin)&&pEq(m.subjects,input.leaves["control/subjects.json"].pin));
 const template=JSON.parse(input.controls_template), actualControls={};
 for(const name of ["SOURCE","INPUT","AUTHORITY"])actualControls["control/Root-"+name+".json"]=JSON.parse(input.leaves["control/Root-"+name+".json"].raw);
 function at(o,p){return p.split("/").slice(1).reduce((v,k)=>v[k.replace(/~1/g,"/").replace(/~0/g,"~")],o);}
 function set(o,p,v){const ks=p.split("/").slice(1).map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let q=o;for(const k of ks.slice(0,-1))q=q[k];q[ks.at(-1)]=v;}
 check("exact ten fillable pointers",template.fillable_control_pointers.length===10);
 const filled=JSON.parse(JSON.stringify(template.templates)), inversed=JSON.parse(JSON.stringify(actualControls));
 const fieldPairs=[];
 for(const s of template.fillable_control_pointers){const [path,p]=s.split("#"),value=at(actualControls[path],p);check("only null template field "+s,at(filled[path],p)===null&&value!==null);set(filled[path],p,value);set(inversed[path],p,null);fieldPairs.push({pointer:s,before:null,after:value});}
 for(const path of Object.keys(filled)){
  check("whole permitted controls forward "+path,same(filled[path],actualControls[path]));
  check("whole permitted controls inverse "+path,same(inversed[path],template.templates[path]));
  const before=JSON.stringify(template.templates[path],null,2)+"\n",after=JSON.stringify(filled[path],null,2)+"\n";
  check("complete original rendered control bytes "+path,after===input.leaves[path].raw);
  pairs.push({path,before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(after),complete_utf8:after},forward:fieldPairs.filter(x=>x.pointer.startsWith(path+"#")),inverse:fieldPairs.filter(x=>x.pointer.startsWith(path+"#")).reverse().map(x=>({pointer:x.pointer,before:x.after,after:null}))});
 }
 const s=actualControls["control/Root-SOURCE.json"],i=actualControls["control/Root-INPUT.json"],g=actualControls["control/Root-AUTHORITY.json"];
 check("genuine fixed SOURCE packet",pEq(s.source_packet,input.source_pin));
 check("exact accepted independent SOURCE review",pEq(s.independent_review,input.source_review_pin));
 check("Root SOURCE adoption pins",pEq(input.Root_adoption.SOURCE,input.source_pin)&&pEq(input.Root_adoption.independent_review,input.source_review_pin));
 for(const x of [s,i,g])check("Root issuer "+x.schema,x.issuer==="Root"&&x.organizer_id===301&&pEq(x.manifest,input.leaves["control/manifest.json"].pin));
 check("SOURCE approval",s.approval==="APPROVE_FIXED_SOURCE_ONLY");
 check("current Source/INPUT linkage",pEq(i.source_control,input.leaves["control/Root-SOURCE.json"].pin));
 check("current SOURCE/INPUT authority linkage",pEq(g.source_control,input.leaves["control/Root-SOURCE.json"].pin)&&pEq(g.input_control,input.leaves["control/Root-INPUT.json"].pin));
 for(const x of [i,g])check("fixed branch and parent "+x.schema,x.branch===expected.branch&&x.controller_parent===expected.parent);
 check("exact uses unchanged",same(g.uses,m.uses));
 check("fixed one run attempt/two children",g.uses.workflow_runs===1&&g.uses.attempts===1&&g.uses.final11_fresh_invocations===1&&g.uses.final11_progress_invocations===1);
 for(const key of ["Git_commit_writes","Git_ref_writes","accounting_worker_invocations","canonical_test_invocations","map_edits","native_invocations","original_LOG_requests","original_ZIP_requests","owner_probe_invocations","real_map_reads","redirects","request_retries"])check("zero "+key,g.uses[key]===0);
 check("INPUT subject selection complete",same(i.subject_selection,m.subject_selection)&&pEq(i.subjects,m.subjects));
 check("exact actual count is provenance only",i.subject_selection.actual_canonical_count===1016&&i.subject_selection.expected_fixture_methods===31&&i.subject_selection.canonical_execution===0&&i.subject_selection.native_execution===0&&i.subject_selection.real_map_input===null);
 for(const key of ["final11_current_source","final11_current_review","final11_bound_source","final11_bound_review","discovery_data","discovery_adoption"])check("full accepted subject lineage "+key,pEq(s[key],m[key]));
 const start=Date.parse(g.issued_at),end=Date.parse(g.expires_at),now=Date.parse(input.observed_at);
 check("finite exact authority interval",g.issued_at==="2026-12-29T09:19:16Z"&&g.expires_at==="2026-12-29T10:04:16Z"&&end-start===2700000&&start<=now&&now<end);
 check("exact current fence domain",same(g.ownership,{assembly:29,transport:31,organization:35}));
 for(const [key,row] of Object.entries(input.leases)){
  check("whole lease pin "+key,pEq(H.pin(row.raw),row.pin)&&pEq(row.pin,g.ownership_evidence[key]));
  const t=JSON.parse(row.raw).task;
  check("actual active owned lease "+key,t.agentNumber===301&&t.owner==="bowen"&&t.status==="active"&&t.fence===g.ownership[key]&&t.updatedAt<=now&&now<t.expiresAt);
 }
 let rendered=input.workflow_template,inverse=input.leaves[".github/workflows/infrastructure-probe.yml"].raw;const workflowSpans=[];
 for(const name of ["SOURCE","INPUT","AUTHORITY"]){const token="__ROOT_"+name+"_PIN_JSON__",value=canonical(input.leaves["control/Root-"+name+".json"].pin);check("one workflow placeholder "+name,rendered.split(token).length===2);check("one current workflow pin "+name,inverse.split(value).length===2);const offset=rendered.indexOf(token);rendered=rendered.replace(token,value);inverse=inverse.replace(value,token);workflowSpans.push({token,value});}
 check("whole three-token workflow forward",rendered===input.leaves[".github/workflows/infrastructure-probe.yml"].raw);
 check("whole three-token workflow inverse",inverse===input.workflow_template&&pEq(H.pin(inverse),s.workflow_template));
 pairs.push({path:".github/workflows/infrastructure-probe.yml",before:{identity:H.pin(input.workflow_template),complete_utf8:input.workflow_template},after:{identity:H.pin(rendered),complete_utf8:rendered},forward:workflowSpans,inverse:workflowSpans.slice().reverse().map(x=>({token:x.value,value:x.token}))});
 for(const [name,path] of [["MANIFEST","control/manifest.json"],["RUNNER","control/run.py"],["PUBLISHER","control/publish.py"]]){
  const match=rendered.match(new RegExp("P196_"+name+"_PIN: '([^']+)'"));
  check("actual operative workflow "+name,!!match&&same(JSON.parse(match[1]),input.leaves[path].pin));
 }
 check("step-level run-root expressions",rendered.split("P196_RUN_ROOT: ").length===4);
 check("single token exposure step",rendered.split("P196_GIT_TOKEN: ").length===2);
 const b=JSON.parse(input.leaves["control/subjects.json"].raw);
 check("eleven whole subjects",b.files.length===11&&m.subject_files.length===11);
 for(const x of b.files){const expected=m.subject_files.find(y=>y.path===x.path);check("whole subject identity "+x.path,!!expected&&x.mode==="100644"&&pEq(H.pin(x.complete_utf8),x.identity)&&pEq(x.identity,expected.identity));}
 check("two exact phase names",same(m.phases.map(x=>x.name),["final11-fresh","final11-progress"]));
 check("exact fourteen and seventeen methods",m.phases[0].methods.length===14&&m.phases[1].methods.length===17);
 for(const p of m.phases){check("exact phase limits "+p.name,p.wall===45&&p.cpu===45&&p.term===2&&p.reap===3&&p.FSIZE===1048576);const f=b.files.find(x=>x.path===p.source);check("exact phase fixture source "+p.name,!!f&&pEq(f.identity,p.source_identity));}
 check("retained child memory/streams",m.caps.child_AS===1073741824&&m.caps.child_stack===67108864&&m.caps.child_FSIZE===1048576&&m.caps.each_child_stream===1048576);
 check("retained finite output limits",m.outputs.length===12&&m.caps.selected_output_posts===13&&m.caps.publisher_output_files===20&&g.uses.immutable_blob_POSTs_maximum===21&&m.caps.publisher_aggregate_decoded===12582912);
 check("historical manifest actual slots stay null",Object.values(m.actual).every(x=>x===null));
 return {schema:"p196.current31.independent-actual-checks.v1",checks,passed:checks.length,failed:0,whole_pairs:pairs,raw_commit:null,commit:expected.commit,tree:expected.tree,parents:[expected.parent],observed_at:input.observed_at,scope:"ACTUAL_CONTROL_AND_SOURCE_CLOSURE_ONLY",runtime:null,activation:null};
};