function checkGuard27ActivationCorrection(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),P=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),J=n=>JSON.parse(I[n].raw);
 for(const [n,w]of Object.entries(I)){eq("Complete correction input "+n,H.textPin(w.raw),P(w.pin));ok("Whole readback "+n,w.readback===true);}
 const inv=J("activation_correction_inverse"),before=I.controller.raw,after=I.activation_corrected_controller.raw,bw=I.workflow.raw,aw=I.activation_corrected_workflow.raw,oldInt=J("interface"),ni=J("activation_corrected_interface"),nt=J("activation_corrected_template"),ot=J("template"),map=J("activation_corrected_map"),qual=J("activation_author_qualification");
 eq("Exactly two corrected documents",inv.documents.map(x=>x.name),["controller","workflow"]);
 for(const [n,newName]of [["controller","activation_corrected_controller"],["workflow","activation_corrected_workflow"]]){
  const d=inv.documents.find(x=>x.name===n);eq("Complete before pin "+n,d.before,P(I[n].pin));eq("Complete after pin "+n,d.after,P(I[newName].pin));eq("Complete before text "+n,d.before_utf8,I[n].raw);eq("Complete after text "+n,d.after_utf8,I[newName].raw);eq("Single exact region "+n,d.regions.length,1);
  let text=d.before_utf8;for(const [j,r]of d.regions.entries()){eq("ASCII byte coordinate "+n+":"+j,H.utf8(text.slice(0,r.offset)).length,r.offset);eq("Exact old span "+n+":"+j,text.slice(r.offset,r.offset+r.before.length),r.before);text=text.slice(0,r.offset)+r.after+text.slice(r.offset+r.before.length);}eq("Whole forward "+n,text,d.after_utf8);
  for(const r of [...d.regions].reverse()){eq("Exact new span "+n,text.slice(r.offset,r.offset+r.after.length),r.after);text=text.slice(0,r.offset)+r.before+text.slice(r.offset+r.after.length);}eq("Whole reverse "+n,text,d.before_utf8);
 }
 eq("Only one old filename occurrence",before.split('"original-guard26-ACTIVATE.json"').length-1,1);
 eq("Exact sole controller correction",after,before.replace('"original-guard26-ACTIVATE.json"','"original-guard27-ACTIVATE.json"'));
 eq("Exact sole workflow pin correction",aw,bw.replace("CONTROLLER_PIN="+JSON.stringify(P(I.controller.pin)),"CONTROLLER_PIN="+JSON.stringify(P(I.activation_corrected_controller.pin))));
 const oldRead=before.match(/Path\(os\.environ\["RUNNER_TEMP"\]\)\/"([^"]+)"\)\.read_bytes\(\)/)?.[1],newRead=after.match(/Path\(os\.environ\["RUNNER_TEMP"\]\)\/"([^"]+)"\)\.read_bytes\(\)/)?.[1];
 const writer=aw.match(/\(root\/"([^"]+)"\)\.write_bytes\(activation_raw\)/)?.[1];
 eq("Historical mismatch explicitly retained",[oldRead,writer],["original-guard26-ACTIVATE.json","original-guard27-ACTIVATE.json"]);
 eq("Corrected reader writer filename equality",newRead,writer);eq("Corrected exact filename",newRead,"original-guard27-ACTIVATE.json");
 ok("Controller reader uses RUNNER_TEMP",after.includes('Path(os.environ["RUNNER_TEMP"])'));
 ok("Workflow writer uses RUNNER_TEMP",aw.includes('root=pathlib.Path(os.environ["RUNNER_TEMP"])'));
 eq("No obsolete26 temporary filename remains",after.match(/original-guard26-[^"'\s]*/g)||[],[]);
 eq("No obsolete26 workflow temporary path",aw.match(/original-guard26-[^"'\s]*/g)||[],[]);
 const controllerWrite=aw.match(/\(root\/"([^"]+)"\)\.write_bytes\(raw\)/)?.[1],controllerExecute=aw.match(/run: python3 "\$RUNNER_TEMP\/([^"]+)"/)?.[1];
 eq("Written controller is executed",controllerWrite,controllerExecute);eq("Current controller temporary filename",controllerWrite,"original-guard27-controller.py");
 ok("Guard executes before current validation",after.includes("a=activation_guard();m=validate_inputs(a)"));
 ok("Current controller output directory",after.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard27-"+os.environ["GITHUB_RUN_ID"])'));
 ok("Current workflow output directory",aw.includes("path: ${{ runner.temp }}/p196-original-guard27-${{ github.run_id }}/"));
 ok("Current input directory",after.includes('INPUTS=OUT.parent/("p196-original-guard27-inputs-"+os.environ["GITHUB_RUN_ID"])'));
 ok("Current restored cache directory",after.includes('imports=OUT.parent/("original-guard27-restored-cache-"+os.environ["GITHUB_RUN_ID"])'));
 const checkpoint=after.match(/^CHECKPOINT_ROOT="([^"]+)"/m)?.[1],workflowPath=after.match(/^WORKFLOW_PATH="([^"]+)"/m)?.[1],actPath=aw.match(/^\s*ACTIVATION_PATH="([^"]+)"/m)?.[1];
 eq("Current checkpoint root",checkpoint,"research/checkpoints/494839-original-guard27");eq("Activation contents route matches controller",actPath,checkpoint+"/ACTIVATE.json");ok("Trigger matches activation path",aw.includes("      - "+actPath));eq("Current workflow path",workflowPath,".github/workflows/research-494839-original-guard27-once.yml");
 const funcs=t=>{const starts=Array.from(t.matchAll(/^def ([A-Za-z_0-9]+)\(/gm));return Object.fromEntries(starts.map((x,i)=>[x[1],t.slice(x.index,i+1<starts.length?starts[i+1].index:t.length)]));},bf=funcs(before),af=funcs(after);
 eq("Function set unchanged",Object.keys(af),Object.keys(bf));
 for(const k of Object.keys(bf))eq("Exact function preservation "+k,af[k],k==="activation_guard"?bf[k].replace('"original-guard26-ACTIVATE.json"','"original-guard27-ACTIVATE.json"'):bf[k]);
 eq("Interface immutable list qualifies changed guard",ni.immutable_functions,oldInt.immutable_functions.filter(x=>x!=="activation_guard"));
 const normalized=JSON.parse(JSON.stringify(ni));normalized.primary=oldInt.primary;normalized.whole_inverses=oldInt.whole_inverses;normalized.paths=oldInt.paths;normalized.immutable_functions=oldInt.immutable_functions;delete normalized.activation_filename_correction;
 eq("Other complete interface content unchanged",normalized,oldInt);
 eq("Current interface primary controller",ni.primary.controller,P(I.activation_corrected_controller.pin));eq("Current interface primary workflow",ni.primary.workflow,P(I.activation_corrected_workflow.pin));eq("Current interface template",ni.primary.template,P(I.activation_corrected_template.pin));
 for(const k of ["authority","manifest","selection"])eq("Unchanged primary "+k,ni.primary[k],oldInt.primary[k]);
 eq("Current interface correction inverse",ni.whole_inverses.activation_filename_correction,P(I.activation_correction_inverse.pin));
 eq("Remaining inverse chain literal",Object.fromEntries(Object.entries(ni.whole_inverses).filter(([k])=>k!=="activation_filename_correction")),oldInt.whole_inverses);
 eq("Current path contract temp",ni.paths.activation_temporary_filename,newRead);eq("Current path contract stage",ni.paths.controller_stage_path,checkpoint+"/CONTROLLER.py");
 eq("Other path contracts literal",Object.fromEntries(Object.entries(ni.paths).filter(([k])=>!["controller_stage_path","activation_temporary_filename"].includes(k))),oldInt.paths);
 eq("Template only two changed bindings",nt,{...ot,controller:P(I.activation_corrected_controller.pin),workflow:P(I.activation_corrected_workflow.pin)});eq("Template stage remains null",nt.stage_commit,null);
 eq("Correction map historical map",map.historical_map,P(I.final_map.pin));eq("Correction map historical append",map.historical_append,P(I.final_append.pin));eq("Current correction placements8",map.entries.length,8);
 const projected=new Map(J("final_map").entries.concat(J("final_append").entries).map(x=>[x.path,x]));
 for(const row of map.entries)projected.set(row.path,row);
 eq("Uppercase custody path mapped",projected.get(checkpoint+"/CONTROLLER.py")?.sha,I.activation_corrected_controller.pin.git_blob);
 eq("Lowercase author alias mapped",projected.get(checkpoint+"/controller.py")?.sha,I.activation_corrected_controller.pin.git_blob);
 eq("Workflow mapped",projected.get(workflowPath)?.sha,I.activation_corrected_workflow.pin.git_blob);
 for(const n of ["controller","authority","workflow"]){const tail=n==="controller"?"controller.py.txt":n==="authority"?"authority.json":"workflow.yml.txt";eq("Historical disabled copy retained "+n,projected.get(checkpoint+"/disabled_history/"+tail)?.sha,I[n].pin.git_blob);}
 ok("Controller stage custody requires uppercase alias",after.includes('stage_files=[(CHECKPOINT_ROOT+"/CONTROLLER.py",self_pin),'));
 for(const [k,n]of [["current_disabled_controller","activation_corrected_controller"],["current_disabled_workflow","activation_corrected_workflow"],["whole_inverse","activation_correction_inverse"],["historical_author_interface","interface"],["historical_author_map","final_map"]])eq("Current owner qualification "+k,qual[k],P(I[n].pin));
 eq("No new source or driver or data changes",qual.source_or_driver_or_data_changes,0);
 eq("Root freeze field contract unchanged",ni.root_freeze_fields,oldInt.root_freeze_fields);
 return{schema:"P196_GUARD27_ACTIVATION_CORRECTION_INDEPENDENT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),historical_defect:"Controller26 versus workflow27 temporary activation filename",stage_path_obligation:"Both current uppercase CONTROLLER.py and lowercase controller.py aliases must receive the corrected Root-frozen controller identity.",scope:{source_changes:0,driver_changes:0,data_changes:0,controller_body_regions:1,workflow_pin_regions:1},execution:0};
}
