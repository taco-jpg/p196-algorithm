function independentEight18Review(d,U) {
  const checks=[];
  const c=(name,pass,detail=null)=>checks.push({name,pass:Boolean(pass),...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const j=p=>JSON.parse(d.bodies[p]);
  const pin=s=>({bytes:U.utf8(s).length,sha256:U.sha256(s),git_blob_sha1:U.gitBlob(s)});
  const paths=Object.keys(d.bodies).sort();
  const rows=d.packetTree.tree.filter(x=>x.type==="blob");
  const actual=new Map(rows.map(x=>[x.path,x]));
  c("candidate commit",d.commit.sha==="f5f690dde616a2e0e3c5c79eab2193ff7b2961ac");
  c("candidate tree",d.commit.tree.sha==="4d49dfe0391bce1b1f0e88ce1e47146b003e8d83");
  c("sole genuine accepted parent",eq(d.commit.parents.map(x=>x.sha),["d7493b9d9a69416f562034db819e02e266ce8e36"]));
  c("complete packet tree",d.packetTree.truncated===false&&rows.length===35&&paths.length===35);
  c("actual path set",eq(rows.map(x=>x.path).sort(),paths));
  const complete=[];
  for(const path of paths){
    const body=d.bodies[path], p=pin(body), a=actual.get(path);
    c(path+": actual byte count",a?.size===p.bytes);
    c(path+": actual Git object",a?.sha===p.git_blob_sha1);
    c(path+": actual file mode",a?.mode==="100644");
    c(path+": fetched complete body Git",d.files[path]?.sha===p.git_blob_sha1);
    complete.push({path,mode:a?.mode,...p});
  }
  for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){
    for(const row of j(name).rows){
      const p=pin(d.bodies[row.path]);
      c(name+":"+row.path+": full pin",eq(p,{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
      c(name+":"+row.path+": actual mode",actual.get(row.path)?.mode===row.mode);
    }
  }
  const treeMap=t=>new Map(t.tree.map(x=>[x.path,{mode:x.mode,type:x.type,sha:x.sha}]));
  for(const [label,parent,current,changed] of [
    ["root",d.parentTree,d.rootTree,"research"],
    ["research",d.parentResearch,d.researchTree,"checkpoints"]
  ]){
    const a=treeMap(parent),b=treeMap(current);
    c(label+": same entry names",eq([...a.keys()].sort(),[...b.keys()].sort()));
    for(const [p,v] of a)if(p!==changed)c(label+":"+p+": unchanged",eq(v,b.get(p)));
  }
  const pc=treeMap(d.parentCheckpoints),cc=treeMap(d.checkpointsTree);
  c("only one packet directory added",cc.size===pc.size+1&&!pc.has("f86-ten-eight-eighteen-tail-source-20261225"));
  for(const [p,v] of pc)c("historical checkpoint:"+p,eq(v,cc.get(p)));
  c("packet subtree exact",cc.get("f86-ten-eight-eighteen-tail-source-20261225")?.sha===d.packetTree.sha);
  for(const row of j("AUTHORITY_BINDINGS.json").rows){
    const orig=d.originals[row.path];
    c("genuine original body:"+row.path,orig?.content===d.bodies[row.path]);
    c("genuine original blob:"+row.path,orig?.sha===row.git_blob_sha1);
    c("genuine original complete pin:"+row.path,eq(pin(orig.content),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
  }
  c("author readback hash",U.sha256(d.authorReadback)==="0dc9563db98b472bd8a6e237462acad7bc5efacc7e68d2644bccf4274fddc1d3");
  const ar=JSON.parse(d.authorReadback);
  c("author readback candidate exact",ar.candidate.commit===d.commit.sha&&ar.candidate.packet_tree===d.packetTree.sha);
  for(const row of ar.rows)c("author readback crosscheck:"+row.path,eq(pin(d.bodies[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
  const src=d.bodies["draft/OuterElevenTenEightFourNineEighteen.lean.txt"];
  const audit=d.bodies["draft/ImportedAudit.lean.txt"];
  const old=d.bodies["reference/accepted49/OuterElevenTenEightFourNineNext.lean.txt"];
  const pt=j("PUBLIC_TYPES.json"),composition=j("SOURCE_COMPOSITION.json");
  const theorem="actual196_0001000_ten_eight_four_nine_eighteen";
  const nameAt=src.indexOf("theorem "+theorem);
  const type=src.slice(nameAt+("theorem "+theorem).length,src.indexOf(" := by",nameAt));
  const auditAt=audit.indexOf("\nexample");
  const auditType=audit.slice(auditAt+"\nexample".length,audit.indexOf(" := by",auditAt));
  c("literal type exact source",type===pt.literal_full_type);
  c("literal audit exact source type",auditType===type&&pt.literal_audit_type===type);
  c("type independent hash",eq(pin(type),pt.type_hash));
  c("original 17/14 declared",pt.original_binders===17&&pt.original_premises===14);
  c("original binder prefix exact",type.startsWith(composition.original_public_binders.text)&&old.includes(composition.original_public_binders.text));
  c("original binder prefix pin",eq(pin(composition.original_public_binders.text),composition.original_public_binders.pin));
  c("no hidden new antecedent",type.slice(composition.original_public_binders.text.length).startsWith("\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
  c("direct endpoint application audit",audit.includes("exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen."+theorem+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const noComments=s=>{
    let out="",depth=0,str=false;for(let i=0;i<s.length;i++){
      if(depth){if(s.slice(i,i+2)==="/-"){depth++;i++;}else if(s.slice(i,i+2)==="-/"){depth--;i++;}else if(s[i]==="\n")out+="\n";continue;}
      if(!str&&s.slice(i,i+2)==="/-"){depth=1;i++;continue;}
      if(!str&&s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;out+="\n";continue;}
      if(s[i]==='"'&&s[i-1]!=="\\")str=!str;out+=s[i];
    }return {text:out,balanced:depth===0&&!str};
  };
  const clean=noComments(src),cleanAudit=noComments(audit);
  c("closed source comments/strings",clean.balanced&&cleanAudit.balanced);
  c("one public declaration",(clean.text.match(/^theorem /gm)||[]).length===1);
  c("one exact accepted import",eq((clean.text.match(/^import .+$/gm)||[]),["import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]));
  const options=src.match(/^set_option .+$/gm)||[];
  c("options unchanged",eq(options,old.match(/^set_option .+$/gm)||[]));
  c("no admission/custom axiom/native_decide",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(clean.text+"\n"+cleanAudit.text));
  c("no programmatic proof IO",!/\b(run_tac|run_cmd|dbg_trace|IO)\b|#eval/.test(clean.text));
  c("no Fin / opaque grouping / generated closed table",!/\bFin\b|\bGrouped\w*\b|of_decide_eq_true/.test(clean.text));
  c("no adjacent declaration doc-comments",!/-\/\s*\/--/.test(src));
  c("only actual endpoint axiom print",(clean.text.match(/^#print axioms .+$/gm)||[]).length===1);
  c("tail scalar remains 5 by 2 by 2 by 2 source proof",
    src.includes("rcases hw with rfl | rfl | rfl | rfl | rfl\n  all_goals rcases bit_cases u hu with rfl | rfl\n  all_goals rcases bit_cases t ht with rfl | rfl\n  all_goals rcases bit_cases r hr with rfl | rfl\n  all_goals simp [TailCases]"));
  for(const x of composition.exact_copies){
    c("exact accepted copy:"+x.name,src.includes(x.text)&&old.includes(x.text));
    c("exact accepted copy pin:"+x.name,eq(pin(x.text),x.pin));
  }
  const ws=s=>s.replace(/\s+/g," ");
  for(const x of composition.whitespace_only_reuse){
    c("canonical transport tokens:"+x.name,src.includes(x.text)&&ws(old).includes(ws(x.text)));
    c("canonical transport pin:"+x.name,eq(pin(x.text),x.pin));
  }
  const providers=j("API_BINDINGS.json").providers;
  const ac=j("ACCEPTED_INPUTS43.json"),oldAc=j("reference/accepted42.json");
  const m43=new Map(ac.imports.map(x=>[x.module,x]));
  c("accepted43 distinct identities",ac.imports.length===43&&m43.size===43);
  c("source manifest inactive",ac.enabled===false);
  c("no pending accepted roots",ac.pending_roots.length===0&&ac.pending_producers.length===0&&ac.context_conflicts.length===0);
  for(const r of oldAc.imports)c("old42 complete identity:"+r.module,eq(r,m43.get(r.module)));
  for(const k of Object.keys(oldAc).filter(k=>!["enabled","purpose","accepted_roots","imports","authority"].includes(k)))c("unchanged historical field:"+k,eq(oldAc[k],ac[k]));
  for(const [k,v] of Object.entries(oldAc.authority))c("unchanged historical authority:"+k,eq(v,ac.authority[k]));
  const admission=j("ADMISSION_BINDING.json").row;
  c("new accepted input equals genuine original admission",eq(m43.get(admission.module),admission));
  c("source historical mode remains unknown",admission.source.original_mode===null);
  c("object original 0644 retained",admission.object.original_mode===420);
  c("original null trace/key retained",admission.original_acceptance.original_target.trace_sha256===null&&admission.original_acceptance.original_target.canonical_replay_key===null);
  c("exact single accepted root",eq(ac.accepted_roots,[admission.module]));
  const providerPath={
    "P196.Foundations.LychrelDigitSums":"reference/api/LychrelDigitSums.lean.txt",
    "P196.Actual196NongrowthAdjacency.Profiles":"reference/api/Profiles.lean.txt",
    "P196.Actual196NongrowthAdjacency.OuterElevenSupport":"reference/api/OuterElevenSupport.lean.txt",
    "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext":"reference/accepted49/OuterElevenTenEightFourNineNext.lean.txt",
    "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation":"reference/api/OuterElevenTenNinthEightContinuation.lean.txt"
  };
  for(const p of providers){
    const body=d.bodies[providerPath[p.module]];
    c("provider full source pin:"+p.module,eq(pin(body),p.source));
    c("provider accepted source:"+p.module,m43.get(p.module)?.source.sha256===p.source.sha256);
    for(const h of p.headers||[])c("exact API header:"+p.module+":"+h.name,body.includes(h.header));
  }
  const graph=j("EXACT_SOURCE_CLOSURE.json"),nodes=new Map(graph.nodes.map(x=>[x.module,x]));
  c("closure counts",graph.nodes.length===44&&graph.project_edges.length===80&&graph.standard_edges.length===5);
  c("closure distinct nodes",nodes.size===44);
  c("closure root exact",graph.root===pt.module);
  c("new root source only",nodes.get(pt.module)?.status==="SOURCE_ONLY_UNCOMPILED"&&nodes.get(pt.module)?.object_sha256===null);
  for(const r of ac.imports){
    const n=nodes.get(r.module);
    c("closure accepted node:"+r.module,n?.status==="ACCEPTED_ORIGINAL"&&n.source_sha256===r.source.sha256&&n.object_sha256===r.object.sha256&&eq(n.imports,r.imports));
  }
  const computedProject=[],computedStd=[];
  for(const n of graph.nodes)for(const to of n.imports){
    if(nodes.has(to))computedProject.push({from:n.module,to});else computedStd.push({from:n.module,to});
  }
  const sorted=x=>x.map(v=>JSON.stringify(v)).sort();
  c("all exact project edges",eq(sorted(computedProject),sorted(graph.project_edges)));
  c("all exact standard edges",eq(sorted(computedStd),sorted(graph.standard_edges))&&computedStd.every(x=>x.to==="Std"));
  const seen=new Set(),stack=new Set(),cycles=[];
  function walk(n){if(stack.has(n)){cycles.push(n);return;}if(seen.has(n))return;seen.add(n);stack.add(n);for(const v of nodes.get(n)?.imports||[])if(nodes.has(v))walk(v);stack.delete(n);}
  walk(graph.root);c("full reachable acyclic closure",seen.size===44&&cycles.length===0);
  const run=j("reference/accepted49/run.json"),out=j("reference/accepted49/OUTCOME.json"),review=j("reference/accepted49/INDEPENDENT_ACTUAL_REVIEW.json");
  c("genuine original accepted outcome",out.status==="ACCEPTED_EXACT_ONE_ENDPOINT"&&run.status==="passed"&&review.status==="PASS_INDEPENDENT_ORIGINAL_EIGHT49_CUSTODY");
  c("genuine original identity",out.original.run_id===51867739175&&out.original.job_id===160357323025&&out.original.run_attempt===1);
  c("one original accepted target",run.targets.length===1&&run.targets[0].module===admission.module&&run.targets[0].status==="passed");
  c("one unchanged original object",run.targets[0].object_sha256===admission.object.sha256&&out.object.sha256===admission.object.sha256&&out.object.bytes===admission.object.bytes);
  c("original source and audit exact",run.targets[0].source_sha256===pin(old).sha256&&run.targets[0].audit_sha256===pin(d.bodies["reference/accepted49/ImportedAudit.lean.txt"]).sha256);
  c("original three stages",eq(run.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  for(const s of run.stages){
    c("original "+s.stage+" success",s.status==="passed"&&s.returncode===0);
    c("original "+s.stage+" same object",Object.values(s.postcheck.new_object_hashes).length===1&&Object.values(s.postcheck.new_object_hashes)[0]===admission.object.sha256);
    c("original "+s.stage+" full42 guard",s.postcheck.status==="passed"&&s.postcheck.accepted_import_count===42&&s.postcheck.restored_objects.status==="passed"&&s.postcheck.failures.length===0&&s.postcheck.mode_failures.length===0);
    c("original "+s.stage+" runtime5151 guard",s.postcheck.runtime.status==="passed"&&s.postcheck.runtime.actual_entries===5151&&s.postcheck.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  }
  c("original axioms standard three",eq(Object.values(run.targets[0].endpoint_axioms)[0],["propext","Classical.choice","Quot.sound"]));
  c("no old execution/key updates original gate",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0);
  const model=j("model/ORIGINAL_MODEL_RESULT.json"),slice=j("model/REUSED_U18_SLICE.json");
  c("model exact source binding",slice.source_result_sha256===pin(d.bodies["model/ORIGINAL_MODEL_RESULT.json"]).sha256&&slice.source_script_sha256===pin(d.bodies["model/ORIGINAL_MODEL.py"]).sha256);
  c("read-only incoming U18 filter",eq(slice.incoming_rows,model.incoming_rows.filter(x=>x.U[9]===18)));
  c("read-only future U18 filter",eq(slice.future_rows,model.future_rows.filter(x=>x.U9===18)));
  c("read-only joined U18 filter",eq(slice.joined_correlations,model.joined_correlations.filter(x=>x[0]===18)));
  c("stored slice observed counts",slice.incoming_rows.length===104&&slice.future_rows.length===371&&slice.joined_correlations.length===29);
  c("model observations no execution or realization",slice.original_model_executed_here===false&&slice.new_assignment_enumeration===false&&slice.actual_word_witness_claimed===false&&slice.actual_orbit_reachability_claimed===false);
  const expected=[[0,0,5],[1,0,5],[1,0,6],[2,0,6],[3,0,6],[9,0,5],[9,0,6],[9,1,9]];
  c("eight explicit source alternatives",eq(j("MATHEMATICAL_PROVENANCE.json").steps.find(x=>x.name==="public_join").support,expected));
  const status=j("STATUS.json");
  c("source-only pending statuses",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_source_review==="PENDING"&&status.object_sha256===null&&status.trace_sha256===null&&status.canonical_replay_key===null&&status.actual_axioms===null);
  c("zero reported source/model/provider/ref runs",["source_compile_count","old_source_compile_count","replay_count","audit_count","model_execution_count","provider_acquisition_count","ref_updates"].every(k=>status[k]===0));
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_DATA_AND_SOURCE_BINDINGS":"FAILED_INDEPENDENT_CHECKS",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,complete_body_bindings:complete,counts:{bodies:paths.length,bytes:complete.reduce((n,x)=>n+x.bytes,0),accepted_inputs:43,nodes:44,project_edges:80,standard_edges:5},execution:{candidate_source:false,model:false,author_checker:false,Lean:false,controller:false,helper:false,provider:false,ref_mutation:false},qualification:"Text, identity, graph and existing-record checks only. No Lean elaboration, arithmetic model generation, finite proof evaluation, binary replay or runtime admission."};
}
