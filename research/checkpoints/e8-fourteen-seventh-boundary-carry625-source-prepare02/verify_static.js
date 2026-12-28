(function VerifyQ14Source03Preparation02(I, texts, H, G) {
  const rows = [], clone = x => JSON.parse(JSON.stringify(x)), json = x => JSON.stringify(x, null, 2) + "\n";
  const same = (a,b) => JSON.stringify(H.canon(a)) === JSON.stringify(H.canon(b));
  const add = (name, pass, evidence) => rows.push({name, pass:!!pass, ...(evidence===undefined?{}:{evidence})});
  const textOf = role => { const p=I.roles[role]; if(!p||typeof texts[p.git_blob]!=="string") throw Error("Missing ordinary input "+role); return texts[p.git_blob]; };
  const doc = role => JSON.parse(textOf(role));
  const identity = (name, t, p) => { const actual=G.textPin(t); for(const k of ["git_blob","sha256","bytes"])add(name+":"+k, actual[k]===p[k]); };
  for(const [role,p] of Object.entries(I.roles)) identity("full input "+role,textOf(role),p);
  const C=doc("config"), api=doc("control_api"), inverse=doc("control_inverse"), contract=doc("contract"), runtime=doc("runtime");
  const P=eval(textOf("derivation_helpers")), U=eval(textOf("extraction_helpers"))(H,G);
  const B={driver:textOf("baseline_driver"),workflow:textOf("baseline_workflow"),validation:api.functions.find(f=>f.name==="validate_primitive_plan").before.text};
  for(const k of ["outer","proof_plan","static","descriptor","required105","input_bindings"]) B[k]=doc("baseline_"+k);
  const N={validation:textOf("source_adapter"),descriptor:doc("current_descriptor"),required105:doc("current_required105"),input_bindings:doc("current_input_bindings")};
  const generated=eval(textOf("generator"))(B,C,N,H,G,P);
  for(const k of ["driver","workflow","outer","proof_plan","static","descriptor","required105","input_bindings"]){
    const t=typeof generated[k]==="string"?generated[k]:json(generated[k]);
    add("complete executed-baseline derivation "+k,t===textOf("current_"+k));
    add("complete selected output identity "+k,same(generated.pins[k],I.roles["current_"+k]));
  }
  for(const [kind,original,current] of [["driver",B.driver,textOf("current_driver")],["workflow",B.workflow,textOf("current_workflow")]]){
    const part=inverse[kind];add(kind+" complete forward",P.apply(original,part.groups)===current);
    add(kind+" complete reverse",P.apply(current,part.groups,true)===original);
    let s=original;
    for(const [i,g]of part.groups.entries()){
      add(kind+" region count "+i,g.count===g.before_offsets.length&&g.count===g.after_offsets.length);
      for(const [j,p]of g.before_offsets.entries()) add(kind+" before region "+i+":"+j,s.slice(p,p+g.before.length)===g.before);
      s=P.apply(s,[g]);
      for(const [j,p]of g.after_offsets.entries()) add(kind+" after region "+i+":"+j,s.slice(p,p+g.after.length)===g.after);
    }
    add(kind+" group sequence exact",s===current);
  }
  function applyJSON(original,entry,reverse){
    let result=clone(original);
    const groups=reverse?[...entry.groups].reverse():entry.groups;
    for(const g of groups){
      const exists=reverse?g.after_present:g.before_present, value=reverse?g.after:g.before;
      const targetExists=reverse?g.before_present:g.after_present, target=reverse?g.before:g.after;
      let parent=result;
      for(const key of g.path.slice(0,-1))parent=parent[key];
      const last=g.path.at(-1);
      if(g.path.length===0){if(!same(result,value))throw Error("JSON root before");result=clone(target);continue;}
      if(Object.hasOwn(parent,last)!==exists||(exists&&!same(parent[last],value)))throw Error("JSON inverse path "+g.path.join("/"));
      if(targetExists)parent[last]=clone(target);else delete parent[last];
    }
    for(const change of entry.key_order_changes??[]){
      const order=reverse?change.before:change.after;
      let parent=null,value=result;
      for(const key of change.path){parent=value;value=value[key];}
      if(!same([...Object.keys(value)].sort(),[...order].sort()))throw Error("JSON key-order scope");
      const ordered=Object.fromEntries(order.map(k=>[k,value[k]]));
      if(parent===null)result=ordered;else parent[change.path.at(-1)]=ordered;
    }
    return result;
  }
  for(const [k,e]of Object.entries(inverse.json)){
    add("JSON complete forward "+k,json(applyJSON(B[k],e,false))===textOf("current_"+k));
    add("JSON complete reverse "+k,json(applyJSON(doc("current_"+k),e,true))===textOf("baseline_"+k));
    for(const [i,g]of e.groups.entries()){
      add("JSON fixed leaf "+k+":"+i,Array.isArray(g.path)&&typeof g.before_present==="boolean"&&typeof g.after_present==="boolean");
    }
  }
  const adapter=doc("source_adapter_inverse");
  add("adapter baseline exact",adapter.complete_before===B.validation);
  add("adapter current exact",adapter.complete_after===N.validation);
  add("adapter forward",P.apply(B.validation,adapter.groups)===N.validation);
  add("adapter reverse",P.apply(N.validation,adapter.groups,true)===B.validation);
  add("adapter only three source-schema regions",adapter.groups.length===3);
  const slice=(t,a,b)=>t.slice(t.indexOf(a),b?t.indexOf(b,t.indexOf(a)):undefined);
  for(const [name,a,b]of [
    ["original source and evidence prefix","def validate_primitive_plan","    specification, packet, peer, checks ="],
    ["accepted input ancestry","    admission, parent_admission, sixth_proof",'    need(source_dependencies["schema"]'],
    ["accepted complete suppliers and private aliases","    for module, proof, source_key, object_key in (","    seen = set()"],
    ["complete graph closure and original controls","    seen = set()",null]
  ])add("unchanged validation "+name,slice(B.validation,a,b)===slice(N.validation,a,b));
  const oldFns=U.declarations(B.driver),newFns=U.declarations(generated.driver);
  add("42 complete functions",oldFns.length===42&&newFns.length===42&&api.functions.length===42);
  const changed=[];
  for(const [i,entry]of api.functions.entries()){
    const a=oldFns[i],b=newFns[i];if(a.text!==b.text)changed.push(a.name);
    add("function name "+i,a.name===b.name&&entry.name===a.name);
    add("function signature "+a.name,a.header===b.header&&entry.header_unchanged===true);
    for(const [side,actual,source]of [["before",a,B.driver],["after",b,generated.driver]]){
      const e=entry[side];add("complete function "+side+" "+a.name,e.text===actual.text&&source.slice(e.start_utf16,e.end_utf16)===e.text);
      add("contained function header "+side+" "+a.name,e.header===actual.header&&e.header_start_utf16>=e.start_utf16&&e.header_end_utf16<=e.end_utf16&&source.slice(e.header_start_utf16,e.header_end_utf16)===e.header);
      add("function body identity "+side+" "+a.name,same(e.pin,G.textPin(e.text)));
      add("function header identity "+side+" "+a.name,same(e.header_pin,G.textPin(e.header)));
    }
    add("unchanged function flag "+a.name,entry.whole_unchanged===(a.text===b.text));
  }
  add("exact changed function set",same(changed,["common","validate_primitive_plan"]));
  add("forty complete bodies unchanged",api.unchanged_complete_body_count===40&&changed.length===2);
  add("common only namespace",newFns.find(f=>f.name==="common").text===C.identity_groups.reduce((s,g)=>s.split(g.before).join(g.after),oldFns.find(f=>f.name==="common").text));
  add("seven nested functions",api.nested_functions.length===7);
  for(const f of api.nested_functions){
    add("nested unchanged full "+f.name,f.before.text===f.after.text&&B.driver.includes(f.before.text)&&generated.driver.includes(f.after.text));
    add("nested unchanged header "+f.name,f.before.header===f.after.header);
    add("nested current body span "+f.name,generated.driver.slice(f.after.start_utf16,f.after.end_utf16)===f.after.text);
    add("nested current header span "+f.name,generated.driver.slice(f.after.header_start_utf16,f.after.header_end_utf16)===f.after.header&&f.after.header_end_utf16<=f.after.end_utf16);
  }
  const gg=U.globals(generated.driver);
  for(const[k,v]of Object.entries({HELPERS:generated.outer.helpers,STAGING:generated.outer.staging,STATIC_INPUTS:generated.outer.staging.static_inputs,BUNDLE_BINDINGS:generated.static.bundle_files,TARGET_ORDER:generated.proof_plan.target_order,TARGET_BINDINGS:generated.proof_plan.modules,EXPECTED_COUNTS:generated.proof_plan.target_counts,EXPECTED_SCOPE:generated.proof_plan.scope,SOURCE_CONTROL_BINDINGS:generated.outer.staging.source_control_bindings,LIMITS:generated.outer.limits}))
    add("complete driver constant "+k,same(gg[k]?.value,v));
  add("resource limits exact",same(generated.outer.limits,B.outer.limits)&&same(generated.outer.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}));
  const ps=generated.proof_plan,stage=ps[C.names.stage],st=generated.outer.staging;
  for(let i=0;i<465;i++)add("original evidence dictionary "+i,same(ps.evidence[i],B.proof_plan.evidence[i]));
  for(let i=0;i<21;i++)add("original support dictionary "+i,same(ps.support_files[i],B.proof_plan.support_files[i]));
  add("evidence and support lengths",ps.evidence.length===484&&ps.support_files.length===30);
  const appended=[...st.evidence_copies,...st.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
  add("exact appended evidence sequence",same(ps.evidence.slice(465),appended));
  add("exact appended support sequence",same(ps.support_files.slice(21),st.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
  add("exact stage helper sequence",same(stage.source_control_installations,st.source_control_bindings));
  const rename=s=>C.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),s);
  for(const[i,row]of st.source_control_bindings.entries()){
    const old=B.outer.staging.source_control_bindings[i];
    add("unchanged helper record "+i,same(row,{...old,control_path:rename(old.control_path)}));
    const leaf=runtime.paths.find(r=>r.path===row.control_path);
    add("actual helper checkout "+i,leaf&&leaf.sha256===row.sha256&&leaf.bytes===row.bytes&&!leaf.opaque);
  }
  add("nine installed helper controls",st.source_control_bindings.length===9);
  const current=st.source_control_bindings.find(x=>x.role==="current_sixth_carry625_input_and_future_result_intake");
  add("current279f exact",current.sha256==="20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"&&current.bytes===95776);
  add("old c458 and c6b retained",st.source_control_bindings.some(x=>x.sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26")&&st.source_control_bindings.some(x=>x.sha256==="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"));
  const sourceAPI=doc("source_api"),deps=doc("source_dependencies"),packet=doc("source_packet"),peer=doc("source_genuine"),checks=doc("source_genuine_checks"),authorCustody=doc("source_author_custody"),wholeChecks=doc("source_author_whole"),root=doc("source_root_adoption"),req=N.required105,actual=doc("actual_map"),descriptor=N.descriptor,bindings=N.input_bindings;
  add("source bytes unchanged",same(G.textPin(textOf("source_source")),C.source.source));
  add("one module two endpoints",ps.target_order.length===1&&ps.target_order[0]===C.names.module&&ps.modules[C.names.module].endpoints.length===2);
  add("exact source/API/packet/peer binding",[sourceAPI.source,packet.source,peer.source,authorCustody.source,root.source].every(x=>same(x,C.source.source)));
  add("exact two public types",same(sourceAPI.public_endpoints,packet.public_endpoints)&&same(packet.public_endpoints,peer.public_endpoints)&&descriptor.targets[0].intended_types.every((t,i)=>t.statement===sourceAPI.public_endpoints[i].header));
  for(const e of sourceAPI.public_endpoints){
    add("explicit inlet zero "+e.name,e.header.includes("(he : sixthLastLowAtNine k R=0)"));
    add("explicit inlet one "+e.name,e.header.includes("(hf : sixthLastLowAtTen k R=1)"));
    add("same positive return and width "+e.name,e.header.includes("(hk : 0<k)")&&e.header.includes("ReturningRightCaps (304*k) R")&&e.header.includes("(hw : 7≤(R 0).length)"));
  }
  add("source alias exact",descriptor.staged_source_alias.author_path===packet.source_path&&descriptor.staged_source_alias.staged_path===ps.modules[C.names.module].path&&same(descriptor.staged_source_alias.pin,C.source.source));
  add("source own declaration count",sourceAPI.own_declarations.length===25);
  const sourceText=textOf("source_source");
  for(const d of sourceAPI.own_declarations){add("current own complete declaration "+d.name,sourceText.slice(d.start_utf16,d.end_utf16)===d.full);add("current own full header "+d.name,sourceText.slice(d.header_start_utf16,d.header_end_utf16)===d.header);}
  add("accepted625 complete map",Object.keys(actual).length===625);
  add("accepted105 only",Object.keys(req.records).length===105&&Object.keys(deps.records).length===105&&same(req.records,deps.records)&&same(req.records,B.required105.records));
  for(const[name,record]of Object.entries(req.records))add("exact complete original accepted record "+name,same(actual[name],record));
  const order=req.ordered_required_modules,pos=new Map(order.map((x,i)=>[x,i]));let edges=0;
  add("complete105 unique order",order.length===105&&pos.size===105&&same([...pos.keys()].sort(),Object.keys(req.records).sort()));
  for(const name of order)for(const child of req.records[name].imports)if(child.startsWith("P196.")){edges++;add("dependency before consumer "+child+" -> "+name,pos.has(child)&&pos.get(child)<pos.get(name));}
  add("159 project import edges",edges===159);
  add("exact source DFS order",same(order,deps.ordered_required_modules));
  add("historical required body unchanged",textOf("current_required105")===textOf("source_required105"));
  add("historical target labels explicit",descriptor.required105_qualification.historical_schema===req.schema&&descriptor.required105_qualification.historical_target===req.target&&descriptor.required105_qualification.current_target===C.names.module&&descriptor.required105_qualification.original_body_unchanged===true);
  add("source accepted input unchanged",same(root.accepted_input,packet.accepted_input)&&same(root.accepted_input.identity,generated.outer.accepted_input));
  add("no pending provider",deps.pending_source_dependencies.length===0&&sourceAPI.pending_mathematical_providers.length===0);
  add("peer complete2225",checks.rows.length===2225&&checks.passed===2225&&checks.failed===0&&checks.rows.every(x=>x.status==="PASS"));
  add("root complete16",root.passed===16&&root.failed===0&&root.checks.length===16&&root.checks.every(x=>x.pass===true));
  add("root closes exact peer custody",same(root.peer_custody,C.source.peer_custody)&&same(root.peer_handoff,C.source.peer_handoff)&&same(root.peer_manifest,C.source.peer_manifest)&&same(root.peer_report,C.source.genuine));
  add("root closes exact author custody",same(root.author_custody,C.source.author_custody)&&same(root.author_manifest,C.source.author_manifest)&&same(root.author_handoff,C.source.author_handoff));
  add("historic pending flags retained",authorCustody.current_source_genuine===null&&authorCustody.current_root_source_adoption===null&&packet.status==="CORRECTED_SOURCE_UNCOMPILED_PENDING_INDEPENDENT_SOURCE_REVIEW");
  add("uncompiled and unmeasured",sourceAPI.compiled===false&&root.actual_native_acceptance===null&&root.actual_source_freeze===null&&root.performance_measured===false&&root.OOM_location_unknown===true);
  const env={specification:descriptor,packet,peer,checks,source_api:sourceAPI,source_dependencies:deps,author_custody:authorCustody,whole_checks:wholeChecks,root_source_adoption:root,complete:req,bindings,source_pin:C.source.source,ACCEPTED:generated.outer.accepted_input,TARGET_ORDER:ps.target_order,BRANCH:C.names.branch};
  function chain(s){const m=/^([A-Za-z_]\w*)/.exec(s);if(!m||!Object.hasOwn(env,m[1]))return{known:false};let v=env[m[1]];for(const x of s.matchAll(/\[(?:"([^"]+)"|(\d+))\]/g)){const key=x[1]===undefined?Number(x[2]):x[1];if(v===null||typeof v!=="object"||!Object.hasOwn(v,key))return{known:true,missing:true};v=v[key];}return{known:true,value:v};}
  const guard=adapter.groups.map(g=>g.after).join("\n");
  const re=/([A-Za-z_]\w*(?:\[(?:"[^"]+"|\d+)\])+)\s*(==|!=|is not|is)\s*("(?:\\.|[^"\\])*"|True\b|False\b|None\b|\d+\b|[A-Za-z_]\w*(?:\[(?:"[^"]+"|\d+)\])*)/g;
  let scanned=0;
  for(const m of guard.matchAll(re)){const lhs=chain(m[1]);if(!lhs.known)continue;let rhs;if(/^"/.test(m[3]))rhs={known:true,value:JSON.parse(m[3])};else if(["True","False","None"].includes(m[3]))rhs={known:true,value:{True:true,False:false,None:null}[m[3]]};else if(/^\d+$/.test(m[3]))rhs={known:true,value:Number(m[3])};else rhs=chain(m[3]);if(!rhs.known)continue;scanned++;const eq=!lhs.missing&&!rhs.missing&&same(lhs.value,rhs.value);add("current metadata predicate "+scanned+" "+m[1]+" "+m[2]+" "+m[3],m[2]==="!="||m[2]==="is not"?!eq:eq);}
  add("source metadata predicate coverage",scanned>=80,{scanned});
  add("18 source bundle rows",generated.static.bundle_files.length===18&&generated.static.bundle_file_count===18);
  for(const f of generated.static.bundle_files){
    const leaf=runtime.paths.find(r=>r.path===C.names.cp+"/"+f.path);
    add("source bundle physical input "+f.path,leaf&&leaf.sha256===f.sha256&&leaf.bytes===f.bytes&&!leaf.opaque);
  }
  for(const f of st.evidence_copies){
    const bundle=generated.static.bundle_files.find(r=>r.path==="bundle/"+f.bundle_path);
    add("ordered evidence source "+f.path,bundle&&bundle.sha256===f.sha256&&bundle.bytes===f.bytes);
  }
  add("three unchanged actual metadata rows",same(st.actual_metadata,B.outer.staging.actual_metadata.map(x=>({...x,path:rename(x.path)}))));
  add("current root adoption slot",st.source_root_adoption.git_blob===C.source.root_adoption.git_blob&&!st.source_detached_checks&&!stage.current_source_detached_checks&&stage.current_source_root_adoption.git_blob===C.source.root_adoption.git_blob);
  add("no detached bundle label",!generated.static.bundle_files.some(x=>x.path.includes("DETACHED")));
  add("30 exact staging writes",st.fresh_write_count===30&&generated.counts.total_staging_writes===30);
  const parent=doc("parent_resolution"),leaves=Object.values(parent.leaves),byPath=new Map(leaves.map(x=>[x.path,x]));
  for(const[id,node]of Object.entries(parent.nodes))add("full parent canonical node "+id,node.sha===id&&!node.truncated&&G.treeHash(node.tree)===id);
  add("runtime137 unique",runtime.paths.length===137&&new Set(runtime.paths.map(x=>x.path)).size===137);
  let inherited=0,fresh=0,opaque=0;
  for(const r of runtime.paths){
    add("safe runtime path "+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(s=>!s||s==="."||s===".."));
    if(r.source==="fixed_ROOT177"){inherited++;const e=byPath.get(r.path);add("exact inherited runtime "+r.path,!!e&&e.sha===r.git_blob&&e.mode==="100644"&&e.type==="blob"&&(e.size===undefined||e.size===r.bytes));}
    else{fresh++;add("fresh current runtime absent "+r.path,!byPath.has(r.path));}
    if(r.opaque)opaque++;else{const role="runtime:"+r.path;add("full ordinary runtime "+r.path,same(G.textPin(textOf(role)),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));}
  }
  add("runtime counts",inherited===108&&fresh===29&&opaque===91);
  const baselineRuntime=doc("baseline_runtime");
  add("complete selector namespace",same(runtime.selectors,baselineRuntime.selectors.map(rename)));
  const runtimeSet=new Set(runtime.paths.map(x=>x.path));for(const p of runtime.selectors)add("selector has exact leaf "+p,runtimeSet.has(p));
  add("full runtime bound in API and contract",same(api.runtime_checkout,I.roles.runtime)&&same(contract.runtime_checkout,I.roles.runtime));
  add("fixed ROOT177",same(C.fixed_parent,I.fixed_parent)&&same(runtime.fixed_parent,I.fixed_parent)&&same(api.fixed_parent,I.fixed_parent));
  add("no candidate or actual source invented",runtime.actual_candidate===null&&contract.actual_source_freeze===null&&contract.actual_LOCAL_commit===null&&contract.actual_LOCAL_tree===null&&contract.actual_source_plan===null&&contract.actual_bundle===null&&contract.actual_native_result===null);
  const failed=rows.filter(x=>!x.pass);
  return{schema:"p196.e8-q14-source03-prepare02-complete-static-checks.v1",status:failed.length?"FAIL":"PASS",passed:rows.length-failed.length,failed:failed.length,total:rows.length,source:C.source.source,current:oPins(generated.pins),fixed_parent:C.fixed_parent,rows,failures:failed,actions:{network:0,compiler:0,accepted_replay:0,originals:0,ownlogs:0,refs:0,runtime:0}};
  function oPins(p){return p;}
})
