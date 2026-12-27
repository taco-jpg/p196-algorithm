function(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const I=load("SixthNativeInverse"),A=load("SixthNativeAPI"),P=load("SixthNativePacket"),checks=[],derivations=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});store("SixthNativeRootChecks",checks);if(!pass)throw Error(name);};
 const pincheck=(name,text,p)=>check(name,typeof text==="string"&&eq(G.textPin(text),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}));
 const body=sha=>load("SixthNativeBody_"+sha+"Text");
 for(const r of load("SixthNativeRootReadbacks"))pincheck("complete ordinary input "+r.git_blob,load(r.key+"Text"),r);
 const mappings={wrapper:"wrapper",packer:"packer",diagnostic:"diagnostic",assembler:"selected_existing_assembler",restore:"selected_existing_transport"};
 for(const kind of ["wrapper","packer","diagnostic","workflow","selected_existing_assembler","selected_existing_transport"]){
  const z=I[kind],base=load("SixthNativeBaseline_"+kind+"Text"),cur=body((z.pin||z.current).git_blob);pincheck(kind+" baseline full identity",base,z.baseline);pincheck(kind+" current full identity",cur,z.pin||z.current);
  let x=base,history=[];
  for(let k=0;k<z.groups.length;k++){const g=z.groups[k],pos=[];for(let at=0;(at=x.indexOf(g.from,at))>=0;at+=g.from.length)pos.push(at);check(kind+" exact occurrence positions "+k,eq(pos,g.positions_utf16),{label:g.label,occurrences:pos.length});if(g.count!==undefined)check(kind+" declared count "+k,g.count===pos.length);
   const before=x;for(let n=pos.length-1;n>=0;n--)x=x.slice(0,pos[n])+g.to+x.slice(pos[n]+g.from.length);
   pincheck(kind+" complete intermediate "+k,x,g.after);let reverse=x;for(let n=pos.length-1;n>=0;n--){const at=pos[n]+n*(g.to.length-g.from.length);check(kind+" reverse region "+k+":"+n,reverse.slice(at,at+g.to.length)===g.to);reverse=reverse.slice(0,at)+g.from+reverse.slice(at+g.to.length);}check(kind+" exact full group inverse "+k,reverse===before);history.push({label:g.label,positions:pos,after:g.after});
  }check(kind+" whole forward equality",x===cur);derivations.push({kind,groups:history,complete_forward_and_reverse:true});
 }
 const outerBase=load("SixthNativeBaseline_outer_plan"),outer=load("SixthNativeBody_e645a8394ba641428ec24af00446d2054c544a0d");let forward=JSON.parse(JSON.stringify(outerBase));for(const g of I.outer_plan.root_groups){check("outer before root "+g.key,eq(forward[g.key],g.before));forward[g.key]=g.after;}check("outer full forward exact",eq(forward,outer));let reverse=JSON.parse(JSON.stringify(outer));for(const g of [...I.outer_plan.root_groups].reverse()){check("outer after root "+g.key,eq(reverse[g.key],g.after));reverse[g.key]=g.before;}check("outer full reverse exact",eq(reverse,outerBase));check("resources remain baseline exact",eq(outer.limits,outerBase.limits)&&eq(outer.limits,A.resources));
 const spans=A.function_API.complete_baseline_and_current_spans;check("all 65 functions",spans.length===65);check("59 unchanged functions",spans.filter(x=>x.unchanged).length===59);check("6 changed functions",spans.filter(x=>!x.unchanged).length===6);
 for(const [file,kind]of Object.entries(mappings)){const b=load("SixthNativeBaseline_"+kind+"Text"),c=body((I[kind].pin||I[kind].current).git_blob),rows=spans.filter(x=>x.file===file);
  for(const [side,source]of [["baseline",b],["current",c]]){const defs=[...source.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));check(file+" complete "+side+" definitions",defs.length===rows.length);for(let k=0;k<defs.length;k++){const d=defs[k],row=rows[k][side],end=k+1<defs.length?defs[k+1].start:source.length;check(file+" "+side+" exact span "+d.name,row.name===d.name&&row.start_utf16===d.start&&row.end_utf16===end&&row.text===source.slice(d.start,end));pincheck(file+" "+side+" span identity "+d.name,row.text,row.pin);}}
  for(const r of rows)check(file+" unchanged classification "+r.name,r.unchanged===(r.baseline.text===r.current.text));
 }
 const wf=body(I.workflow.pin.git_blob),wrapper=body(I.wrapper.pin.git_blob);
 check("exact first branch",wf.includes("branches: ["+P.deployment.branch+"]")&&outer.branch===P.deployment.branch);
 check("first attempt explicit",wf.includes("GITHUB_RUN_ATTEMPT")&&wf.includes("'1'")&&wrapper.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 check("no concurrent cancellation",wf.includes("cancel-in-progress: false"));check("read-only workflow permissions",wf.includes("contents: read")&&wf.includes("actions: read")&&!wf.includes("contents: write"));
 check("one target one endpoint",outer.proof.target_count===1&&outer.proof.endpoint_count===1&&eq(outer.proof.target_order,P.scope.target_order));
 check("624 fixed accepted input",eq(outer.accepted_input,P.actual_input.contract)&&outer.accepted_input.pairs===624);
 check("frozen source commit",outer.proof.source_commit==="15599bf7ef01901a0b54eb4494cc5fc1515c47e0");
 check("frozen source tree",outer.proof.source_tree==="817aedaeb44bd719a3ce7f87b409f3868b0d8718");
 check("frozen plan",outer.proof.plan_sha256==="14b5a76eefe038c2faa572275a4b494c209aa169fcba775b1605fd5561401898"&&outer.proof.plan_bytes===295386);
 check("frozen bundle",outer.proof.source_bundle.sha256==="731f470d17dde1c67b9e5313672a40d5fc345328238d101d89012084862addf3"&&outer.proof.source_bundle.bytes===5332798);
 check("actual semantic peer",outer.scope.actual_source_semantic_review.git_blob==="c757064f1aae809fa7d11627ce4a70a705247c1e");
 check("104 complete dependencies",outer.scope.accepted_dependency_count===104&&outer.scope.required_project_dependency_names.length===104&&outer.scope.complete_required_accepted_records.git_blob==="7baf19b8e1cdb44f46358d8558669780ff45c39e");
 check("accepted inputs not recompiled or replayed",outer.scope.accepted_sources_recompiled===false&&outer.scope.accepted_objects_replayed===false);
 check("source unchanged exact",outer.scope.mathematical_sources[0].git_blob==="b304c3c54993e8542698863a5a7d742bd8d02435");
 check("strict gate unchanged",outer.proof.controller_sha256==="12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664");
 check("current validator exact",outer.proof.intake_sha256==="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858");
 check("matching current transport",outer.helpers.content_transport.sha256==="484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2");
 check("fixed proof stage gates",outer.limits.original_proof_stage_limits.address_space_bytes===8589934592&&outer.limits.original_proof_stage_limits.proof_action_cpu_seconds===1200&&outer.limits.original_proof_stage_limits.proof_action_wall_seconds===1210&&outer.limits.original_proof_stage_limits.threads===1);
 check("no uncreated packed blob acquisition",P.actual_input.whole_created===false&&P.actual_input.whole_fetch_forbidden===true);
 const out={schema:"p196.e8.sixth-native-independent-exact-derivations.v1",status:"PASS",checks,check_count:checks.length,derivations,functions:{total:65,unchanged:59,changed:6},outer_roots:I.outer_plan.root_groups.map(x=>x.key),source_unchanged:true,original_acquisitions:0,opaque_body_reads:0,native_invocations:0,mathematical_acceptance:false};store("SixthNativeRootDerivations",out);return out;
}
