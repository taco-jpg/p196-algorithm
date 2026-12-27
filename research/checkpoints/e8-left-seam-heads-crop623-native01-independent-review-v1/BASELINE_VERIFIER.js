async function verifyLeftNativeBaseline(){
 const G=eval(load("n2_GSource")),H=eval(load("n2_HSource")),getTree=eval("("+load("n2_GetTree")+")");
 const subject=load("lnp_custody").value.subject,b=load("lnp_BaselineCanonical"),candidate=load("lnp_WholeChecks"),B=load("n2_Blobs");
 const nodes={}; const checks=[],check=(id,pass,evidence={})=>checks.push({id,result:pass?"PASS":"FAIL",evidence}),eq=(a,c)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(c));
 const root=b.root_tree,curMap=new Map(candidate.runtime_checkout.map(x=>[x.path,x.entry])),bindings=[];
 for(const x of b.nodes){const fresh=await getTree(x.sha);check("baseline:complete-node:"+x.path,eq(fresh.tree,x.complete_metadata.tree)&&G.treeHash(fresh.tree)===x.sha,{tree:x.sha});}
 async function resolve(tree,path){const parts=path.split("/"),chain=[];for(let i=0;i<parts.length;i++){const m=await getTree(tree),e=m.tree.find(x=>x.path===parts[i]);nodes[tree]=m;chain.push({path:parts.slice(0,i).join("/"),tree});if(!e)return{entry:null,chain};if(i===parts.length-1)return{entry:e,chain};if(e.type!=="tree")return{entry:null,chain};tree=e.sha;}}
 for(const x of b.paths){const actual=await resolve(root,x.path);check("baseline:executed-control:"+x.path,actual.entry?.sha===x.entry.sha&&actual.entry?.type===x.entry.type&&actual.entry?.mode===x.entry.mode,{actual:actual.entry,expected:x.entry});bindings.push({path:x.path,...actual});}
 const d=load("lnp_CheckoutDescriptor"),opaqueInputs=d.paths.filter(x=>x.path.endsWith(".bin")&&x.origin==="UNCHANGED_EXACT_ROOT144_LEAF");
 check("baseline:70-existing-parts",opaqueInputs.length===70);
 for(let i=0;i<opaqueInputs.length;i+=3){
  const batch=opaqueInputs.slice(i,i+3),rs=await Promise.allSettled(batch.map(x=>resolve(root,x.path)));
  for(let j=0;j<rs.length;j++){if(rs[j].status!=="fulfilled")throw rs[j].reason;const x=batch[j],v=rs[j].value,now=curMap.get(x.path);check("baseline:part-exact:"+x.path,!!v.entry&&v.entry.sha===now.sha&&v.entry.mode===now.mode&&v.entry.size===now.size,{original_executed:v.entry,current:now});bindings.push({path:x.path,...v});}
 }
 const ad=jsonParse("b3ca65715a3434d5ec2b8abf83158319585b6acd"),rootProof=load("lnp_plan").value.proof;
 function jsonParse(id){return JSON.parse(B[id].text);}
 check("original-source:root-admission-not-replay",ad.original_acquisitions===0&&ad.opaque_reads===0&&ad.local_source_remote_gets===0&&ad.native_invocations===0);
 const primary=load("lnp_manifest").value.primary_payloads,unique=load("lnp_manifest").value.all_unique_ordinary_payloads;
 check("custody:primary70",primary.length===70&&primary.reduce((n,x)=>n+x.pin.bytes,0)===12504780);
 check("custody:ordinary87",unique.length===87&&unique.reduce((n,x)=>n+x.pin.bytes,0)===15965382);
 check("custody:current-pins",load("lnp_custody").value.subject.packet.git_blob===load("lnp_packet").pin.git_blob&&load("lnp_custody").value.manifest.git_blob===load("lnp_manifest").pin.git_blob);
 return{schema:"e8-left-seam-heads-native01-independent-executed-baseline-bindings-v1",subject,executed_baseline_commit:load("lnp_BaselineCommit"),checks,check_count:checks.length,failures:checks.filter(x=>x.result!=="PASS"),complete_original_control_and_part_metadata:bindings,complete_canonical_nodes:nodes,source_bundle_only_not_read:ad.actual_source.bundle,actions:{original_acquisitions:0,opaque_body_reads:0,local_commit_gets:0,runtime_calls:0,ref_writes:0}};
}
