function buildNative654Templates(before,H){
 const output={},stages=[];
 function change(s,regex,value,name,file){const matches=[...s.matchAll(regex)];if(!matches.length)return s;stages.push({file,name,pattern:regex.source,flags:regex.flags,before_matches:matches.map(m=>({offset:m.index,text:m[0]})),replacement:value});return s.replace(regex,value);}
 for(const file of ["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"]){
  let s=before[file];
  const literal=[["native652","native654"],["original651","original652"],["Original651","Original652"],["ORIGINAL651","ORIGINAL652"],["copy651","copy652"],["copy362","copy367"],["exact362","exact367"],["selected362","selected367"],["Selected362","Selected367"],["SELECTED362","SELECTED367"],["all362","all367"],["core695","core700"],["run30","run29"],["Run30","Run29"],["Exact30","Exact29"],["exact30","exact29"],["Incomplete30","Incomplete29"],["PASS_30_","PASS_29_"],["and30","and29"],["fixed30","fixed29"],["and195","and189"],["52164235060","52171748365"]];
  for(const [a,b] of literal)s=change(s,new RegExp(a,"g"),b,"literal "+a+" -> "+b,file);
  for(const [a,b] of [[695,700],[362,367],[724,734],[30,29],[195,189],[297440013,304191108],[1297076255,1307091228],[2222041710,2238807778]])s=change(s,new RegExp("\\b"+a+"\\b","g"),String(b),"current numeric "+a+" -> "+b,file);
  s=change(s,/^PLAN_SHA = "[a-f0-9]{64}"$/gm,'PLAN_SHA = "__NATIVE654_PLAN_SHA_PENDING_FINAL_BINDINGS__"',"final plan placeholder",file);
  s=change(s,/^CORE_SHA = "[a-f0-9]{64}"$/gm,'CORE_SHA = "4f3e5cf998df105e99a586de46b41a649bc4590d03549433625e3faef177b275"',"current700 core",file);
  if(file==="workflow.template.yml.txt")s=change(s,/--manifest-sha [a-f0-9]{64}/g,"--manifest-sha __NATIVE654_MANIFEST_SHA_PENDING_FINAL_BINDINGS__","final runtime manifest placeholder",file);
  output[file]=s;
 }
 return{schema:"p196-native654-exact-template-transform/v1",status:"INERT_PROVISIONAL_FINAL_DIGEST_PLACEHOLDERS",templates:output,stages,baseline_identities:Object.fromEntries(Object.keys(output).map(k=>[k,H.id(before[k])])),current_identities:Object.fromEntries(Object.entries(output).map(([k,t])=>[k,H.id(t)]))};
}