function buildControls(data,H,G){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pin=t=>G.textPin(t,H),j=x=>JSON.stringify(x,null,2)+"\n";
 const need=(p,m)=>{if(!p)throw Error(m);},py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}":String(x);
 const {config:c,built,bDriver,bWorkflow,bOuter,bFunctions,bAssignments,sourceAuthority,supplierBlock,inheritedBindings}=data;
 function editor(initial){let value=initial;const groups=[];return {apply(label,before,after,count){need(before.length>0&&before!==after,label+" nonempty change");const observed=value.split(before).length-1;need(observed===(count??observed)&&observed>0,label+" count "+observed);const beforePin=pin(value),regions=[];let pos=0,delta=0,index;while((index=value.indexOf(before,pos))>=0){regions.push({start:index,end:index+before.length,new_start:index+delta,new_end:index+delta+after.length});delta+=after.length-before.length;pos=index+before.length;}value=value.split(before).join(after);groups.push({label,before,after,count:observed,regions,before_text:beforePin,after_text:pin(value)});},get text(){return value;},groups};}
 const val=bFunctions.find(x=>x.name==="validate_primitive_plan").body,v=editor(val);
 const start=val.indexOf("    specification, packet, peer, checks =");
 const end=val.indexOf('    admission, crop_proof, bindings =');
 need(start>0&&end>start,"source authority boundaries");
 v.apply("replace_exact_current_source_authority",val.slice(start,end),sourceAuthority,1);
 const a=v.text.indexOf("    supplier_texts, supplier_roles = {}, {}"),b=v.text.indexOf("    seen = set()",a);
 v.apply("bind_all11_supplier_texts_48_spans_and9_aliases",v.text.slice(a,b),supplierBlock,1);
 v.apply("current_public_statement_schema",'[item["header"] for item in source_api["public_endpoints"]]','[item["statement"] for item in source_api["public_types"]]',1);
 v.apply("current_declaration_schema",'source_api["current_declarations"]','source_api["declarations"]',1);
 v.apply("current_original100_records_field",'source_dependencies["original622_records"]','source_dependencies["original100_records"]',2);
 v.apply("two_endpoint_stage_counts",'stage["endpoint_counts"] == [1]','stage["endpoint_counts"] == [2]',1);
 const e=editor(bDriver);e.apply("target_specific_validator",val,v.text,1);
 const changes={BRANCH:c.branch,WORKFLOW:c.workflow,SCHEMA:"e8-seven-sixteen-crop623-source-prepare-plan-v1",C11:c.ci,STATIC_INPUTS:built.stage.static_inputs,INPUT_CHECKPOINT:c.checkpoint,STAGING:built.stage,BUNDLE_BINDINGS:built.staticFiles.bundle_files,NEW_PLAN:c.source_plan_path,EVIDENCE_PREFIX:c.evidence_prefix,LOCAL_BRANCH:c.local_branch,COHORT_ID:c.cohort,TARGET_ORDER:built.targetOrder,TARGET_BINDINGS:built.targetBindings,EXPECTED_COUNTS:built.counts,EXPECTED_SCOPE:built.scope};
 for(const [name,value]of Object.entries(changes)){const old=bAssignments.find(x=>x.name===name);need(!!old,"global "+name);const trailing=old.raw.match(/\s*$/)[0];e.apply("global_"+name,old.raw,name+" = "+py(value)+trailing,1);}
 const renames=[["normalized standalone PrefixClock","reviewed standalone SevenSixteen"],["normalized PrefixClock","reviewed SevenSixteen"],["PrefixClock","SevenSixteen"],["PREFIX_CLOCK","SEVEN_SIXTEEN"],["prefix_clock","seven_sixteen"],["prefix-clock","seven-sixteen"]];
 for(const [before,after]of renames)if(e.text.includes(before))e.apply("identity_"+before,before,after);
 e.apply("exact_runtime_bundle_count","manifest[\"bundle_file_count\"] == len(manifest[\"bundle_files\"]) == 24","manifest[\"bundle_file_count\"] == len(manifest[\"bundle_files\"]) == 23",1);
 e.apply("exact_bundle_copy_diagnostic","Exact 24-input copy readback differs","Exact 23-input copy readback differs",1);
 e.apply("exact_fresh_data_count",'len(prepared) == len({name for name, _ in prepared}) == 27','len(prepared) == len({name for name, _ in prepared}) == 26',1);
 e.apply("exact_all_fresh_write_count",'STAGING["fresh_write_count"] == 34','STAGING["fresh_write_count"] == 33',1);
 e.apply("two_selected_endpoints_output",'"selected_endpoint_count": 1','"selected_endpoint_count": 2',1);
 e.apply("two_selected_endpoints_guard",'record["selected_endpoint_count"] == 1','record["selected_endpoint_count"] == 2',1);
 e.apply("two_printed_endpoints",'"printed_endpoints": 1','"printed_endpoints": 2',2);
 const driver=e.text,driverPin=pin(driver);
 const outer=clone(bOuter);outer.schema="e8-seven-sixteen-crop623-source-prepare-plan-v1";outer.branch=c.branch;outer.workflow_path=c.workflow;outer.runner={path:c.ci+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes};outer.staging=clone(built.stage);
 const outerText=j(outer),outerPin=pin(outerText);
 const w=editor(bWorkflow);
 const selectorMatch=w.text.match(/          sparse-checkout: \|\n((?:            \/[^\n]+\n)+)/);need(!!selectorMatch,"sparse selectors");
 const oldSelections=selectorMatch[1].trim().split("\n").map(x=>x.trim().slice(1));
 const keep=oldSelections.filter(p=>!p.startsWith("research/checkpoints/e8-prefix-clock-crop623-source-prepare01/")&&!p.startsWith("research/ci/e8_prefix_clock_crop623_source_prepare01_v1/")&&p!==".github/workflows/research-e8-prefix-clock-crop623-source-prepare01.yml");
 need(eq([...keep].sort(),inheritedBindings.map(x=>x.path).sort())&&keep.length===85,"all85 inherited selected leaves");
 const added=[c.workflow,c.ci+"/hosted_primitive_two_prepare.py",c.ci+"/plan.json",c.ci+"/STATIC_FILES.json",...built.rows.map(x=>c.checkpoint+"/bundle/"+x.path),...built.staticFiles.maintenance_files.map(x=>c.ci+"/"+x.path)];
 const selectors=[...keep,...added].sort();need(new Set(selectors).size===selectors.length&&selectors.length===116,"116 exact runtime leaves");
 const selectorText=selectors.map(x=>"            /"+x+"\n").join("");
 w.apply("exact_sparse_runtime_inventory",selectorMatch[1],selectorText,1);
 for(const [before,after]of [["EightBulkFourHeadPrefixClockExclusion","EightBulkSevenSixteenSecondCover"],["PrefixClock","SevenSixteen"],["PREFIX_CLOCK","SEVEN_SIXTEEN"],["prefix_clock","seven_sixteen"],["prefix-clock","seven-sixteen"]])if(w.text.includes(before))w.apply("identity_"+before,before,after);
 w.apply("outer_plan_digest",pin(data.bOuterText).sha256,outerPin.sha256,1);
 const workflow=w.text,workflowPin=pin(workflow);
 function replay(before,groups){let t=before;for(const g of groups){need(eq(pin(t),g.before_text)&&g.regions.length===g.count,"forward "+g.label);for(const r of [...g.regions].reverse()){need(t.slice(r.start,r.end)===g.before,"forward region "+g.label);t=t.slice(0,r.start)+g.after+t.slice(r.end);}need(eq(pin(t),g.after_text),"forward identity "+g.label);}return t;}
 function reverse(after,groups){let t=after;for(const g of [...groups].reverse()){need(eq(pin(t),g.after_text)&&g.regions.length===g.count,"reverse "+g.label);for(const r of [...g.regions].reverse()){need(t.slice(r.new_start,r.new_end)===g.after,"reverse region "+g.label);t=t.slice(0,r.new_start)+g.before+t.slice(r.new_end);}need(eq(pin(t),g.before_text),"reverse identity "+g.label);}return t;}
 need(replay(bDriver,e.groups)===driver&&reverse(driver,e.groups)===bDriver,"driver exact inverse");
 need(replay(bWorkflow,w.groups)===workflow&&reverse(workflow,w.groups)===bWorkflow,"workflow exact inverse");
 return {driver,driverPin,outer,outerText,outerPin,workflow,workflowPin,selectors,addedRuntime:added,driverGroups:e.groups,workflowGroups:w.groups,validatorGroups:v.groups,oldValidator:val,newValidator:driver.slice(driver.indexOf("def validate_primitive_plan("),driver.indexOf("def prepare("))};
}
