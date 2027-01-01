function checkGuard27Freeze(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),P=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const [n,w]of Object.entries(I)){eq("Freeze input identity "+n,H.textPin(w.raw),P(w.pin));ok("Freeze whole readback "+n,w.readback===true);}
 const v=JSON.parse(I.freeze_inverse.raw),intf=JSON.parse(I.interface.raw),a=JSON.parse(I.authority.raw),fa=JSON.parse(I.frozen_authority.raw);
 eq("Freeze interface",v.interface,P(I.interface.pin));eq("Freeze author API",v.author_api,P(I.final_api.pin));eq("Exactly declared five fields",v.exact_fields,intf.root_freeze_fields);eq("Exactly three frozen files",v.files.map(f=>f.name),["authority","controller","workflow"]);
 for(const n of ["authority","controller","workflow"]){
   const f=v.files.find(f=>f.name===n);
   eq("Whole inverse before pin "+n,f.before,P(I[n].pin));eq("Whole inverse after pin "+n,f.after,P(I["frozen_"+n].pin));eq("Whole inverse before text "+n,f.before_text,I[n].raw);eq("Whole inverse after text "+n,f.after_text,I["frozen_"+n].raw);
 }
 eq("Authority structural five-field scope",fa,{...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true});
 const changes={
   authority:[['"status": "DISABLED_AWAITING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],['"execution_authorized": false','"execution_authorized": true']],
   controller:[['PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],["AUTHORITY_PIN="+JSON.stringify(P(I.authority.pin)),"AUTHORITY_PIN="+JSON.stringify(P(I.frozen_authority.pin))]],
   workflow:[["          CONTROLLER_PIN="+JSON.stringify(P(I.controller.pin)),"          CONTROLLER_PIN="+JSON.stringify(P(I.frozen_controller.pin))]]
 };
 for(const [n,cs]of Object.entries(changes)){
   let text=I[n].raw;
   for(let j=0;j<cs.length;j++){const [old,rep]=cs[j];eq("Single forward freeze assignment "+n+":"+j,text.split(old).length-1,1);text=text.replace(old,rep);}
   eq("Whole independently constructed forward "+n,text,I["frozen_"+n].raw);
   for(let j=cs.length-1;j>=0;j--){const [old,rep]=cs[j];eq("Single inverse freeze assignment "+n+":"+j,text.split(rep).length-1,1);text=text.replace(rep,old);}
   eq("Whole independently constructed reverse "+n,text,I[n].raw);
 }
 const funcs=raw=>{const starts=Array.from(raw.matchAll(/^def ([A-Za-z0-9_]+)\(/gm));return Object.fromEntries(starts.map((m,i)=>[m[1],raw.slice(m.index,i+1<starts.length?starts[i+1].index:raw.indexOf('\nif __name__',m.index)>-1?raw.indexOf('\nif __name__',m.index):raw.length)]));};
 eq("Every current function byte literal under freeze",funcs(I.frozen_controller.raw),funcs(I.controller.raw));
 eq("Manifest identity unchanged",fa.manifest,P(I.manifest.pin));eq("Selection identity unchanged",fa.selection,P(I.selection.pin));eq("Current936 identity unchanged",fa.current_consumption_context,a.current_consumption_context);eq("Authority selected identities unchanged",fa.source_ids,a.source_ids);
 eq("Source/driver scope unchanged declaration",v.source_driver_manifest_selection_context_unchanged,true);eq("No execution in freeze record",v.source_provider_type_execution,0);eq("No refs in freeze record",v.refs,0);
 return {schema:"P196_GUARD27_INDEPENDENT_ROOT_FIVE_FIELD_FREEZE_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:0};
}
