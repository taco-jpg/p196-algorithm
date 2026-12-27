(function buildControls() {
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const old=load("prep3r02_Base_Driver").text, spans=load("prep3r02_ConstantSpans");
 const oc=load("prep3r02_BaseConstants"),nc=load("prep3r02_CurrentConstants");
 const canonical=x=>JSON.stringify(x), groups=[];
 const py=value=>{
   const s=JSON.stringify(value,null,4);let o="",quoted=false,escaped=false;
   for(let i=0;i<s.length;){const c=s[i];if(quoted){o+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}
     if(c==='"'){quoted=true;o+=c;i++;continue;}
     let done=false;for(const [a,b] of [["true","True"],["false","False"],["null","None"]])if(s.slice(i,i+a.length)===a){o+=b;i+=a.length;done=true;break;}
     if(!done){o+=c;i++;}
   }return o;
 };
 for(const s of spans)if(canonical(oc[s.name])!==canonical(nc[s.name])){
   const before=old.slice(s.start,s.end),trail=before.match(/\n+$/)?.[0]??"\n";
   groups.push({id:"constant_"+s.name,start_utf16:s.start,old:before,new:s.name+" = "+py(nc[s.name])+trail,kind:"fixed_identity_or_complete_bound_descriptor"});
 }
 const locate=(id,a,b,kind)=>{let at=old.indexOf(a);if(at<0||old.indexOf(a,at+a.length)>=0)throw Error("Nonunique region "+id);groups.push({id,start_utf16:at,old:a,new:b,kind});};
 locate("bundle_count","manifest[\"bundle_file_count\"] == len(manifest[\"bundle_files\"]) == 42","manifest[\"bundle_file_count\"] == len(manifest[\"bundle_files\"]) == 55","fixed_exact_inventory");
 locate("bundle_diagnostic","Exact 42-input copy readback differs","Exact 55-input copy readback differs","fixed_inventory_diagnostic");
 locate("data_write_count","len(prepared) == len({name for name, _ in prepared}) == 45","len(prepared) == len({name for name, _ in prepared}) == 58","fixed_exact_inventory");
 locate("total_write_count","STAGING[\"fresh_write_count\"] == 52","STAGING[\"fresh_write_count\"] == 65","fixed_exact_inventory");
 locate("historical_source_binding",'source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}','source_pin = original["historical_source"]',"historical_review_retained");
 locate("historical_pending_binding",'pending["source"] == {key: provider[key] for key in ("git_blob", "sha256", "bytes")}','pending["source"] == provider["historical_source"]',"historical_review_retained");
 const marker='    component = read_json(pinned(bundle, {key: STAGING["component_profile"][key]';
 const at=old.indexOf(marker);if(at<0||old.indexOf(marker,at+1)>=0)throw Error("adapter point");
 groups.push({id:"current_joint_repair_adapter",start_utf16:at,old:"",new:load("prep3r02_RepairAdapter"),kind:"exact_three_source_repair_receipt_and_inverse_guard"});
 groups.sort((a,b)=>a.start_utf16-b.start_utf16);
 let current="",cursor=0;for(const g of groups){if(g.start_utf16<cursor||old.slice(g.start_utf16,g.start_utf16+g.old.length)!==g.old)throw Error("source overlap");current+=old.slice(cursor,g.start_utf16)+g.new;cursor=g.start_utf16+g.old.length;}current+=old.slice(cursor);
 let reverse=current;for(const g of groups){if(reverse.slice(g.start_utf16,g.start_utf16+g.new.length)!==g.new)throw Error("source reverse "+g.id);reverse=reverse.slice(0,g.start_utf16)+g.old+reverse.slice(g.start_utf16+g.new.length);}if(reverse!==old)throw Error("source full inverse");
 const funcs=text=>{const m=[...text.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)],o={};for(let i=0;i<m.length;i++){let end=i+1<m.length?m[i+1].index:text.indexOf('\nif __name__',m[i].index);if(end<0)end=text.length;o[m[i][1]]={start_utf16:m[i].index,end_utf16:end,text:text.slice(m[i].index,end)};}return o;};
 const beforeFunctions=funcs(old),afterFunctions=funcs(current);if(Object.keys(afterFunctions).length!==42)throw Error("42 functions required");
 const driver={text:current,pin:G.textPin(current)};
 const names=load("prep3r02_Names"),pairs=load("prep3r02_IdentityPairs");
 const remap=v=>typeof v==="string"?pairs.reduce((s,[a,b])=>s.split(a).join(b),v):Array.isArray(v)?v.map(remap):v&&typeof v==="object"?Object.fromEntries(Object.entries(v).map(([k,x])=>[k,remap(x)])):v;
 const plan=remap(load("prep3r02_Base_Plan").value);plan.runner={path:names.controls+"/hosted_primitive_two_prepare.py",sha256:driver.pin.sha256,bytes:driver.pin.bytes};plan.staging=nc.STAGING;
 const planText=JSON.stringify(plan,null,2)+"\n",planRecord={value:plan,text:planText,pin:G.textPin(planText)};
 let wf=load("prep3r02_Base_Workflow").text;const wfGroups=[];
 const swap=(id,a,b)=>{const count=wf.split(a).length-1;if(!count)throw Error("workflow literal "+id);wfGroups.push({id,old:a,new:b,occurrences:count});wf=wf.split(a).join(b);};
 for(let i=0;i<pairs.length;i++){const [a,b]=pairs[i];if(wf.includes(a))swap("identity_"+i,a,b);}
 swap("title","source preparation 01","source preparation 02");
 swap("outer_plan_pin",load("prep3r02_Base_Plan").pin.sha256,planRecord.pin.sha256);
 const newPaths=Object.keys(load("prep3r02_CurrentBundle")).filter(p=>!(p in load("prep3r02_BaseBundle")));
 if(newPaths.length!==13)throw Error("13 exact added bundle paths");
 const markerWf="            /"+names.checkpoint+"/bundle/proof_plan.json";
 if(wf.split(markerWf).length!==2)throw Error("workflow source-plan sparse anchor");
 const extra=newPaths.map(p=>"            /"+names.checkpoint+"/bundle/"+p).join("\n");
 swap("repair_sparse_inputs",markerWf,markerWf+"\n"+extra);
 let back=wf;for(const g of [...wfGroups].reverse()){if(back.split(g.new).length-1!==g.occurrences)throw Error("workflow reverse count "+g.id);back=back.split(g.new).join(g.old);}if(back!==load("prep3r02_Base_Workflow").text)throw Error("workflow full inverse");
 const checkout=[...wf.matchAll(/^            \/([^\n]+)$/gm)].map(m=>m[1]);
 if(new Set(checkout).size!==checkout.length||checkout.length!==148)throw Error("148 unique checkout paths "+checkout.length);
 return {driver,plan:planRecord,workflow:{text:wf,pin:G.textPin(wf)},driver_groups:groups,workflow_groups:wfGroups,functions:{before:beforeFunctions,after:afterFunctions},checkout_paths:checkout};
})
