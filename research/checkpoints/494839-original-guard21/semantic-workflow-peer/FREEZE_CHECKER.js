function checkGuard21Freeze(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const {inverse,interface:it,before,after}=input;
 check("exact five prescribed fields",JSON.stringify(inverse.fields)===JSON.stringify(it.root_freeze.operations));
 check("three whole files",inverse.pairs.length===3);
 check("same interface",H.equal(inverse.interface,input.interface_pin));
 for(const [file,p] of Object.entries(before)){
   const pair=inverse.pairs.find(x=>x.file===file),a=after[file];
   check(file+" pair exists",!!pair);if(!pair)continue;
   check(file+" exact before text",pair.before.text===p.text);
   check(file+" exact after text",pair.after.text===a.text);
   check(file+" before pin",H.equal(H.textPin(p.text),pair.before.pin));
   check(file+" after pin",H.equal(H.textPin(a.text),pair.after.pin));
   check(file+" before published identity",H.equal(H.textPin(p.text),p.pin));
   check(file+" after published identity",H.equal(H.textPin(a.text),a.pin));
 }
 const ba=JSON.parse(before["AUTHORITY.json"].text),aa=JSON.parse(after["AUTHORITY.json"].text);
 const expected={...ba,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true};
 check("authority forward only two fields",JSON.stringify(expected,null,2)+"\n"===after["AUTHORITY.json"].text);
 const reversed={...aa,status:"DISABLED_PREPARATION",execution_authorized:false};
 check("authority reverse only two fields",JSON.stringify(reversed,null,2)+"\n"===before["AUTHORITY.json"].text);
 const oldAuth=JSON.stringify(before["AUTHORITY.json"].pin),newAuth=JSON.stringify(after["AUTHORITY.json"].pin);
 const bc=before["CONTROLLER.py"].text,ac=after["CONTROLLER.py"].text;
 check("controller forward exact two assignments",bc.replace('PLAN_STATUS="DISABLED_PREPARATION"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace('AUTHORITY_PIN='+oldAuth,'AUTHORITY_PIN='+newAuth)===ac);
 check("controller reverse exact two assignments",ac.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_PREPARATION"').replace('AUTHORITY_PIN='+newAuth,'AUTHORITY_PIN='+oldAuth)===bc);
 const bw=before["WORKFLOW.yml"].text,aw=after["WORKFLOW.yml"].text;
 const oldCtrl=JSON.stringify(before["CONTROLLER.py"].pin),newCtrl=JSON.stringify(after["CONTROLLER.py"].pin);
 check("workflow forward exact pin",bw.replace('CONTROLLER_PIN='+oldCtrl,'CONTROLLER_PIN='+newCtrl)===aw);
 check("workflow reverse exact pin",aw.replace('CONTROLLER_PIN='+newCtrl,'CONTROLLER_PIN='+oldCtrl)===bw);
 check("workflow frozen controller pin",aw.includes('CONTROLLER_PIN='+newCtrl));
 check("controller frozen authority pin",ac.includes('AUTHORITY_PIN='+newAuth));
 for(const key of Object.keys(ba).filter(k=>!["status","execution_authorized"].includes(k)))check("authority unchanged "+key,JSON.stringify(ba[key])===JSON.stringify(aa[key]));
 for(const k of ["manifest","selection","source_bundle","public_types","counts"])check("declared unchanged "+k,JSON.stringify(inverse.unchanged[k])===JSON.stringify(it[k]));
 check("no activation created",inverse.activation_file_created===false);
 check("no source/provider/driver entry",inverse.source_or_provider_or_driver_execution===0);
 return {schema:"P196_GUARD21_BOUNDED_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{controller:0,workflow:0,source:0,provider:0,endpoint:0,ref:0}};
}