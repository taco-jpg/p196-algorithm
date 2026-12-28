function compose657Templates(before,H,integerSpans){
 const paths=["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"],after={},textChanges=[],numericChanges=[];
 const renames=[["native656","native657"],["original655","original656"],["Original655","Original656"],["ORIGINAL655","ORIGINAL656"],["copy655","copy656"],["copy368","copy370"],["selected368","selected370"],["Selected368","Selected370"],["SELECTED368","SELECTED370"],["all368","all370"]];
 const numericMap={"705":"707","368":"370","25":"24","163":"155","736":"740","1346209992":"1367945465","2278711685":"2301762035","304976251":"306291128"};
 for(const path of paths){
  let t=before[path];
  for(const[from,to]of renames){const count=t.split(from).length-1;if(count){textChanges.push({path,from,to,count});t=t.split(from).join(to);}}
  const scoped=[["# Fixed25 source-reviewed cohort","# Fixed24 source-reviewed cohort"],["Copy the exact368 saved pairs","Copy the exact370 saved pairs"],["Run25 fixed new targets","Run24 fixed new targets"],["run25 new modules","run24 new modules"],["Exact25 targets and163 audits required","Exact24 targets and155 audits required"],["exact25-target accepted closure","exact24-target accepted closure"],["Incomplete25-target originals","Incomplete24-target originals"],["PASS_25_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING","PASS_24_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"],["all370_and25_sources","all370_and24_sources"]];
  for(const[from,to]of scoped){const count=t.split(from).length-1;if(count){textChanges.push({path,from,to,count});t=t.split(from).join(to);}}
  if(path.endsWith(".py")){
   const spans=integerSpans(t);for(const s of spans.slice().reverse()){const next=numericMap[s.token];if(next){numericChanges.push({path,line:s.line,offset:s.offset,before:s.token,after:next});t=t.slice(0,s.offset)+next+t.slice(s.offset+s.token.length);}}
   if(/^PLAN_SHA = /m.test(t))t=t.replace(/^PLAN_SHA = "[^"]*"$/m,'PLAN_SHA = "PENDING_NATIVE657_PLAN_SHA"');
   if(/^CORE_SHA = /m.test(t))t=t.replace(/^CORE_SHA = "[^"]*"$/m,'CORE_SHA = "41ab922c4f60f94d8089489eac4b642c3148831a25a5573cf389ffc61e3fa4ed"');
  }else{
   const old="P196_Original656_52184156045.zip",next="P196_Original656_52195112493.zip";if(t.split(old).length!==2)throw Error("exact enclosing artifact exclusion");t=t.replace(old,next);textChanges.push({path,from:old,to:next,count:1});
   const sha="942730bff06c8f2200e1c9a8f983bd0097385180267634d271b76ae50d181f44";if(t.split(sha).length!==2)throw Error("workflow manifest substitution");t=t.replace(sha,"PENDING_NATIVE657_MANIFEST_SHA");
  }
  after[path]=t;
 }
 return{schema:"p196-native657-parameter-only-template-composition/v1",before:Object.fromEntries(paths.map(p=>[p,H.id(before[p])])),after:Object.fromEntries(paths.map(p=>[p,H.id(after[p])])),complete_texts:after,textChanges,numericChanges:numericChanges.reverse(),resources_changed:false,provider_algorithms_changed:false};
}