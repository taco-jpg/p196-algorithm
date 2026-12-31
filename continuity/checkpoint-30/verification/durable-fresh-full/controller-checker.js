return function(H,T,packet) {
 const checks=[];function test(name,ok,detail=null){checks.push({name,ok:!!ok,detail});if(!ok)throw Error("DURABLE_ACTUAL_HOLD:"+name);}
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const order=a=>a.map(clean).sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 const same=(a,b)=>JSON.stringify(order(a))===JSON.stringify(order(b));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const plan=JSON.parse(packet.plan.complete_utf8),base={commit:"e021c90370f98dfa97eaf0e9fa6c4b568f0bb097",tree:"25a492bb4435a9c1d48a828e94db298a24c8e334"};
 test("whole exact plan",pinEq(H.pin(packet.plan.complete_utf8),packet.plan.identity));
 test("fixed actual parent and tree",eq(plan.base,base)&&plan.tree==="f2d7f4b80f3a4ec98e8fd1127c46fc7bb98cfb1d");
 test("exact three additions one binding modification",plan.delta.added===3&&plan.delta.modified===1&&plan.delta.deleted===0&&plan.operations.length===4);
 const prefix="docs/audit/migrations/final-full-gate/";
 const expected={
 "durable_build_progress.py":{before:null,after:"c94fc8e217de6031b596916fbe212566724018bf",size:55304},
 "test_durable_build_progress.py":{before:null,after:"2e65f795b8b4fa91e2a5f5321d8d1aebff4296f9",size:23193},
 "durable-progress-contract.json":{before:null,after:"9543037bccad51458b4459aeb2028a548ed49021",size:12024},
 "final-binding.json":{before:"e350b1eb73bdc61234f9e8aa69421b25222eec37",after:"8914e8527035563a567a707130de8f618d44abe1",size:12045248}
 };
 for(const [name,x]of Object.entries(expected)){const o=plan.operations.find(x=>x.path===prefix+name);test("exact selected operation "+name,!!o&&o.mode==="100644"&&o.type==="blob"&&o.before===x.before&&o.after===x.after);}
 const paths=new Set([""]);
 for(const o of plan.operations){const p=o.path.split("/");for(let i=1;i<p.length;i++)paths.add(p.slice(0,i).join("/"));}
 test("complete exact changed directory domain",plan.records.length===5&&eq([...paths].sort(),plan.records.map(x=>x.path).sort())&&packet.actual_trees.length===5);
 const actual=new Map(packet.actual_trees.map(x=>[x.path,x])),before=new Map(),after=new Map(),boundaries=[];
 for(const r of plan.records){
  test("whole before provider "+r.path,pinEq(H.pin(r.before.complete_provider_utf8),r.before.identity));
  const b=JSON.parse(r.before.complete_provider_utf8),v=actual.get(r.path);
  test("complete prior raw directory "+r.path,b.truncated===false&&T(H,b.tree).sha===b.sha);
  test("whole after provider "+r.path,!!v&&pinEq(H.pin(v.complete_provider_utf8),v.identity));
  const a=JSON.parse(v.complete_provider_utf8);
  test("complete actual raw directory "+r.path,a.truncated===false&&T(H,a.tree).sha===a.sha&&a.sha===r.after_sha);
  test("all actual directory tuples equal exact recipe "+r.path,same(a.tree,r.after_entries));
  before.set(r.path,b);after.set(r.path,a);
 }
 for(const r of plan.records){
  const b=before.get(r.path),a=after.get(r.path),map=new Map(b.tree.map(x=>[x.path,clean(x)])),touched=new Set();
  const pathPrefix=r.path?r.path+"/":"";
  for(const o of plan.operations.filter(x=>x.path.startsWith(pathPrefix))){
   const rest=o.path.slice(pathPrefix.length),pieces=rest.split("/"),name=pieces[0];
   if(touched.has(name))continue;touched.add(name);
   const old=map.get(name);
   if(pieces.length===1){
    test("exact original leaf owner "+o.path,o.before===null?!old:!!old&&old.sha===o.before&&old.mode===o.mode&&old.type===o.type);
    map.set(name,{path:name,mode:o.mode,type:o.type,sha:o.after});
   }else{
    const childPath=pathPrefix+name,child=after.get(childPath),oldChild=before.get(childPath);
    test("changed child source join "+childPath,!!old&&old.type==="tree"&&old.mode==="040000"&&!!oldChild&&old.sha===oldChild.sha);
    test("changed child actual join "+childPath,!!child);
    map.set(name,{path:name,mode:"040000",type:"tree",sha:child.sha});
   }
  }
  test("independent complete forward tree "+r.path,T(H,[...map.values()]).sha===a.sha&&same([...map.values()],a.tree));
  const inv=new Map(a.tree.map(x=>[x.path,clean(x)]));
  for(const name of touched){const old=b.tree.find(x=>x.path===name);if(old)inv.set(name,clean(old));else inv.delete(name);}
  test("independent complete inverse tree "+r.path,T(H,[...inv.values()]).sha===b.sha&&same([...inv.values()],b.tree));
  for(const e of b.tree.filter(x=>!touched.has(x.path))){const neo=a.tree.find(x=>x.path===e.path);test("literal directory boundary "+pathPrefix+e.path,!!neo&&same([e],[neo]));boundaries.push({...clean(e),path:pathPrefix+e.path});}
 }
 test("root forward and inverse close",before.get("").sha===base.tree&&after.get("").sha===plan.tree);
 test("all15 exact unchanged boundaries",boundaries.length===15&&same(boundaries,plan.boundaries));
 const b=before.get(prefix.slice(0,-1)).tree,a=after.get(prefix.slice(0,-1)).tree;
 const vendor=JSON.parse(packet.native_vendor.complete_provider_utf8);
 test("whole unchanged vendor tree provider",pinEq(H.pin(packet.native_vendor.complete_provider_utf8),packet.native_vendor.identity)&&vendor.truncated===false&&T(H,vendor.tree).sha===vendor.sha);
 test("vendor tree unchanged before and after",b.find(x=>x.path==="vendor").sha===vendor.sha&&a.find(x=>x.path==="vendor").sha===vendor.sha);
 for(const [name,p]of Object.entries(packet.native_control_identities)){
  const list=name.startsWith("vendor/")?vendor.tree:a,n=name.startsWith("vendor/")?name.slice(7):name;
  const e=list.find(x=>x.path===n),old=(name.startsWith("vendor/")?vendor.tree:b).find(x=>x.path===n);
  test("actual literal native control "+name,!!e&&!!old&&same([e],[old])&&e.mode==="100644"&&e.type==="blob"&&e.sha===p.git_blob&&e.size===p.bytes);
 }
 test("15 and only15 reviewed native control selectors",Object.keys(packet.native_control_identities).length===15);
 for(const [name,x]of Object.entries(expected)){const e=a.find(x=>x.path===name);test("actual complete leaf tuple "+name,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===x.after&&e.size===x.size);}
 for(const r of packet.materialized_input_bodies){test("whole reviewed current materialized body "+r.path,pinEq(H.pin(r.complete_utf8),r.identity)&&expected[r.path].after===r.identity.git_blob);}
 const bound=packet.fresh_binding;
 test("complete binding was reconstructed and admitted SOURCE-only",bound.whole_inverse===true&&bound.identity.git_blob==="8914e8527035563a567a707130de8f618d44abe1"&&bound.identity.bytes===12045248&&bound.complete_parts===18&&bound.whole_connector_GET===false);
 for(const [label,rec]of [["actual",packet.commit],["base",packet.base_commit]]){
  test("whole "+label+" commit provider",pinEq(H.pin(rec.complete_provider_utf8),rec.identity));
  const p=JSON.parse(rec.complete_provider_utf8);
  if(label==="actual")test("actual exact commit ordered parent and root",p.sha==="6220128f77fcb40edbd40e4318bcfbbd46c8e00b"&&p.tree.sha===plan.tree&&p.parents.length===1&&p.parents[0].sha===base.commit&&p.message===packet.commit_request.message);
  else test("base exact commit root",p.sha===base.commit&&p.tree.sha===base.tree);
 }
 test("actual tree CREATE acknowledgement exact",packet.tree_POST.structuredContent?.sha===plan.tree&&!packet.tree_POST.isError);
 test("actual commit CREATE acknowledgement exact",packet.commit_POST.structuredContent?.sha==="6220128f77fcb40edbd40e4318bcfbbd46c8e00b"&&!packet.commit_POST.isError);
 test("current operation has no ref native or authority claim",packet.ref_changes===false&&packet.native_execution===false&&packet.Root_authority===null&&packet.current_92_case_result===null&&packet.native_acceptance===false);
 test("raw commit serialization qualification preserved",packet.observations.raw_commit_serialization.status==="RAW_COMMIT_IDENTITY_NOT_ESTABLISHED_FROM_PROVIDER_FIELDS");
 return {schema:"p196.durable-full-controller.ACTUAL-reproduction.v1",status:"PASS_COMPLETE_TREE_FORWARD_INVERSE",conditions:checks.length,checks,
  actual:{commit:"6220128f77fcb40edbd40e4318bcfbbd46c8e00b",tree:plan.tree},ordered_parents:[base.commit],
  delta:{A:3,M:1,D:0},complete_changed_directories:5,unchanged_boundaries:15,literal_native_controls:15,
  whole_raw_tree_hashes:true,whole_API_commit_readback:true,raw_commit_serialization_claim:false,
  original_Actions_requests:0,ref_changes:false,Python_execution:false,native_execution:false,Root_actual_adoption:null,
  current_92_cases:null,current_snapshot:null,native_acceptance:false};
};