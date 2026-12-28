(function(F,C,N,D,G){
 const clone=x=>JSON.parse(JSON.stringify(x)), j=v=>JSON.stringify(v,null,2)+"\n", mk=v=>{const text=typeof v==="string"?v:j(v);return{text,value:typeof v==="string"?undefined:v,pin:G.textPin(text)}};
 const outer=clone(F.oldouter.value);
 Object.assign(outer,{schema:D.constants.SCHEMA,branch:C.branch,workflow_path:C.workflow,
 runner:{path:C.controls+"/hosted_primitive_two_prepare.py",sha256:D.driver.pin.sha256,bytes:D.driver.pin.bytes},
 helpers:D.helpers,artifacts:D.artifacts,original_intake:D.originalIntake,accepted_input:N.accepted,staging:N.stage});
 const outerfile=mk(outer);
 const oldIn=F.oldcheckout.value.inherited_bindings;
 const inherited=oldIn.filter(r=>r.path.startsWith("research/ci/e8_hosted_native6_wrapper_v1/")||
    r.path.startsWith("research/ci/e8_outer_shifted_second_source_prepare01_v1/")||
    r.path===outer.source.bundle.path).map(r=>({path:r.path,git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes,opaque:r.opaque,authority:"EXECUTED_PREFIX_PREPARATION_CHECKOUT"}));
 const graft=[{path:D.artifacts.delta.parts_manifest.path,...F.actualparts.pin,opaque:false,authority:"ROOT_ADMITTED_FOUNDATION_ORIGINAL_SUBTREE"},
  ...F.actualparts.value.parts.map(r=>({path:r.path,git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes,opaque:true,authority:"ROOT_ADMITTED_FOUNDATION_ORIGINAL_SUBTREE"}))];
 const current=[
 {path:C.workflow,role:"workflow"},
 {path:C.controls+"/hosted_primitive_two_prepare.py",...D.driver.pin,role:"driver"},
 {path:C.controls+"/plan.json",...outerfile.pin,role:"outer"},
 {path:C.controls+"/STATIC_FILES.json",...N.staticfile.pin,role:"static"},
 {path:C.controls+"/reassemble_foundation624.py",...D.assembler.pin,role:"fixed_foundation_parts"},
 {path:C.controls+"/restore_foundation624.py",...F.foundationrestore.pin,role:"unchanged_restore6c"},
 {path:C.controls+"/fixed_input/intake_after_scalar_moving622_v1.py",...F.df79.pin,role:"unchanged_df79"},
 {path:C.controls+"/fixed_input/FOUNDATION624_SOURCE_PINS.json",...F.actualplan.pin,role:"actual_input_plan"},
 ...N.bundle.map(r=>({path:C.cp+"/bundle/"+r.path,...r.file.pin,role:"bundle:"+r.role})),
 ...F.oldcheckout.value.maintenance_aliases.map(r=>({path:C.controls+"/"+r.path.split("/static/")[1].replace(/^/,"static/"),git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes,role:"unchanged_maintenance",original_path:r.path}))
 ];
 const paths=[...inherited,...graft,...current].map(r=>r.path).sort();
 if(paths.length!==new Set(paths).size)throw Error("duplicate paths");
 let workflow=F.oldworkflow.text;
 const oldSparse=workflow.match(/(?<=          sparse-checkout: \|\n)(?:            \/.*\n)+/)[0];
 workflow=workflow.replace(oldSparse,"@@EXACT_CURRENT_SPARSE@@\n");
 const groups=[
 ["e8-prefix-clock-crop623","e8-postseven-late-foundation624"],
 ["e8_prefix_clock_crop623","e8_postseven_late_foundation624"],
 ["prefix_clock_crop623","postseven_late_foundation624"],
 ["accepted_crop623","accepted_foundation624"],
 ["E8 PrefixClock","E8 PostSeven and Late"],
 ["Stage PrefixClock","Stage PostSeven and Late"],
 ["PrefixClock source preparation status","PostSeven/Late source preparation status"],
 ["PREFIX_CLOCK_SOURCE_PREPARATION","POSTSEVEN_LATE_SOURCE_PREPARATION"],
 ["Crop623","Foundation624"],
 [F.oldouter.pin.sha256,outerfile.pin.sha256]
 ];
 for(const[a,b]of groups)workflow=workflow.split(a).join(b);
 workflow=workflow.replace("@@EXACT_CURRENT_SPARSE@@\n",paths.map(p=>"            /"+p+"\n").join(""));
 const before='            \u0024{{ github.workspace }}/e8-postseven-late-foundation624-checkout/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.lean\n';
 const after=N.descriptor.value.target_order.map(n=>'            \u0024{{ github.workspace }}/e8-postseven-late-foundation624-checkout/'+N.targets[n].path+"\n").join("");
 if(!workflow.includes(before))throw Error("fallback target");
 workflow=workflow.replace(before,after);
 const wf=mk(workflow);
 current[0]={path:C.workflow,...wf.pin,role:"workflow"};
 return{outer:outerfile,workflow:wf,inherited,graft,current,paths,originalSparse:oldSparse,identityReplacements:groups,
 fallbackBefore:before,fallbackAfter:after};
})