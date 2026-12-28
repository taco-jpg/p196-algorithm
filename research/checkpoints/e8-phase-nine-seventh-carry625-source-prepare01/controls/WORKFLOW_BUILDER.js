(async function buildWorkflow(){
 const P="seventh_carry625_source_prepare01_",save=eval("("+load(P+"save_function")+")");
 const cfg=load(P+"configuration"),o=load(P+"outer_plan"),old=load(P+"baseline_outer"),st=load(P+"STAGING");
 let s=load(P+"baseline_workflow_text");const groups=[];
 function replace(name,before,after){if(before===after)return;const positions=[];let i=0;while((i=s.indexOf(before,i))>=0){positions.push(i);i+=before.length;}if(!positions.length)throw Error(name);groups.push({name,before,after,count:positions.length,positions_utf16:positions});for(const at of [...positions].reverse())s=s.slice(0,at)+after+s.slice(at+before.length);}
 replace("branch and workflow stem","e8-phase-nine-fifth-carry624-source-prepare03","e8-phase-nine-seventh-carry625-source-prepare01");
 replace("control prefix","e8_phase_nine_fifth_carry624_source_prepare03_v1","e8_phase_nine_seventh_carry625_source_prepare01_v1");
 replace("local source checkout","e8-phase-nine-fifth-carry62403-checkout","e8-phase-nine-seventh-carry62501-checkout");
 replace("target plan and evidence cohort","phase_nine_fifth_carry62403","phase_nine_seventh_carry62501");
 replace("source actual path",load(P+"baseline_target_descriptor").targets[0].path,cfg.source_path);
 replace("restored input root","accepted_carry624","accepted_sixth_carry625");
 replace("outer plan digest",load(P+"baseline_outer_pin").sha256,load(P+"outer_plan_pin").sha256);
 replace("readable cohort","Phase-nine fifth","Phase-nine Seventh");
 replace("readable input","Carry624","Sixth-on-Carry625");
 replace("readable workflow version","source preparation 03","source preparation 01");
 replace("terminal fixed status","FIFTH_SOURCE_PREPARATION_AND_PRESERVATION_PASS","SEVENTH_SOURCE_PREPARATION_AND_PRESERVATION_PASS");
 const oldPaths=load(P+"baseline_checkout_paths"),oldPartPrefix=old.artifacts.delta.parts_manifest.path.slice(0,-11);
 const baseParts=oldPaths.filter(x=>x.startsWith("research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-"));
 const historicalMaintenance=oldPaths.filter(x=>x.startsWith("research/ci/e8_sixth03_carry624_source_prepare01_v1/static/maintenance/"));
 const paths=[
 ...load(P+"static_inputs").maintenance_files.map(x=>cfg.controls+"/"+x.path),
 cfg.workflow,o.source.bundle.path,
 ...Object.values(o.helpers).map(x=>x.path),
 o.artifacts.base.parts_manifest.path,o.artifacts.delta.parts_manifest.path,
 ...baseParts,...load(P+"packed_parts").parts.map(x=>x.path),
 o.original_intake.plan.path,...st.source_control_bindings.map(x=>x.control_path),
 ...historicalMaintenance,
 o.runner.path,cfg.controls+"/plan.json",cfg.controls+"/STATIC_FILES.json",
 ...load(P+"runtime_bundle_rows").map(x=>cfg.checkpoint+"/"+x.path)
 ];
 if(paths.length!==new Set(paths).size)throw Error("duplicate checkout selector");
 const start=s.indexOf("          sparse-checkout: |\n"),end=s.indexOf("      - name:",start);
 const block=s.slice(start,end),newBlock="          sparse-checkout: |\n"+paths.map(x=>"            /"+x+"\n").join("");
 replace("complete exact runtime file selectors",block,newBlock);
 const fallback="            ${{ github.workspace }}/e8-phase-nine-seventh-carry62501-checkout/research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py\n";
 replace("preserve additional mandatory c6b history on failure",fallback,fallback+"            ${{ github.workspace }}/e8-phase-nine-seventh-carry62501-checkout/research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c6b42d5_history.py\n");
 let r=s;for(const g of [...groups].reverse()){for(const at of g.positions_utf16.map((x,i)=>x+i*(g.after.length-g.before.length)).reverse()){if(r.slice(at,at+g.after.length)!==g.after)throw Error("workflow reverse "+g.name);r=r.slice(0,at)+g.before+r.slice(at+g.after.length);}}
 if(r!==load(P+"baseline_workflow_text"))throw Error("whole workflow reverse");
 await save("workflow",s);
 await save("workflow_inverse",JSON.stringify({schema:"e8-seventh-source-prepare-workflow-exact-inverse-v1",baseline:load(P+"baseline_workflow_pin"),current:load(P+"workflow_pin"),groups,group_count:groups.length,region_count:groups.reduce((a,g)=>a+g.count,0),forward_exact:true,reverse_exact:true,rule:"Apply recorded forward regions from right to left inside each sequential group; reverse groups in reverse order, mapping variable-length offsets by their cumulative earlier replacements."},null,2)+"\n");
 store(P+"runtime_checkout_paths",paths);
 return {workflow:load(P+"workflow_pin"),checkout:paths.length,groups:groups.length};
})
