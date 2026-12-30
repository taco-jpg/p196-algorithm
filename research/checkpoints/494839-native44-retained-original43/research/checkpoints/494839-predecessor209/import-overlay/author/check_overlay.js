function checkContextCoreOverlay(originals,outputs,operations,oldApi,newApi,called,graphs,registry,pin,utf8) {
 const checks=[];const C=(id,ok,detail={})=>{checks.push({id,ok,detail});if(!ok)throw Error(id);};
 const oldBy=new Map(Object.values(originals).map(d=>[d.module,d])),newBy=new Map(outputs.map(d=>[d.module,d]));
 C("eight-sources",outputs.length===8);C("five-originals",oldBy.size===5);
 for(const d of [...oldBy.values(),...outputs])C("whole-pin:"+d.pin.git_blob,JSON.stringify(pin(d.text))===JSON.stringify(d.pin));
 for(const op of operations){const cur=newBy.get(op.module);C("current-inverse-pin:"+op.module,cur.pin.git_blob===op.current.git_blob);if(op.creation){C("core-creation:"+op.module,op.creation===cur.text);continue;}
  const old=oldBy.get(op.module);let f=old.text;
  for(const r of [...op.regions].sort((a,b)=>b.position-a.position)){C("forward-region:"+op.module+":"+r.position,f.slice(r.position,r.position+r.old.length)===r.old);f=f.slice(0,r.position)+r.new+f.slice(r.position+r.old.length);}
  C("whole-forward:"+op.module,f===cur.text);let v=cur.text;
  for(const r of [...op.regions].sort((a,b)=>b.current_position-a.current_position)){C("inverse-region:"+op.module+":"+r.current_position,v.slice(r.current_position,r.current_position+r.new.length)===r.new);v=v.slice(0,r.current_position)+r.old+v.slice(r.current_position+r.new.length);}
  C("whole-inverse:"+op.module,v===old.text);
 }
 const prior=new Map(oldApi.map(d=>[d.qualified_name,d]));C("public-union",oldApi.length===31&&newApi.length===31&&new Set(newApi.map(d=>d.qualified_name)).size===31);
 for(const d of newApi){const old=prior.get(d.qualified_name),s=newBy.get(d.module);for(const field of ["full","type","separator","body"])C(field+":"+d.qualified_name,!!old&&d[field]===old[field]);C("reconstruction:"+d.qualified_name,d.type+d.separator+d.body===d.full);for(const field of ["full","type","body"])C(field+"-pin:"+d.qualified_name,JSON.stringify(pin(d[field]))===JSON.stringify(d[field+"_pin"]));C("source-pin:"+d.qualified_name,d.source.git_blob===s.pin.git_blob);C("byte-span:"+d.qualified_name,JSON.stringify(Array.from(utf8(s.text).slice(d.start_byte,d.end_byte)))===JSON.stringify(Array.from(utf8(d.full))));}
 let prints=0;for(const [m,d]of oldBy){const a=d.text.match(/^#print axioms .+$/gm)||[],b=newBy.get(m).text.match(/^#print axioms .+$/gm)||[];C("prints:"+m,JSON.stringify(a)===JSON.stringify(b));prints+=a.length;}C("26-prints",prints===26);
 for(const d of outputs.filter(x=>x.kind==="EXACT_DECLARATION_RELOCATION_CORE"))C("core-print-owner:"+d.module,!/^#print axioms /m.test(d.text));
 C("11-relocations",newApi.filter(d=>prior.get(d.qualified_name).module!==d.module).length===11);
 for(const d of called)C("called-reconstruction:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 for(const g of graphs){C("no-missing:"+g.root,g.missing.length===0);const p=Object.fromEntries(g.order.map((m,i)=>[m,i]));for(const m of g.order)C("order:"+g.root+":"+m,registry[m].imports.every(i=>/^(Std|Lean|Init|Lake)(\.|$)/.test(i)||p[i]<p[m]));for(const tail of ["Terminal22Selected16InitialActual","Terminal22Preimage171EarlierFinite","Terminal22Selected16Free65Guards"])C("removed:"+g.root+":"+tail,!g.order.includes("P196.W20ScalarT240."+tail));}
 return {schema:"p196-context-core-overlay-static-comparison-v1",status:"PASS_SOURCE_ONLY_NOT_INVOKED",checks,check_count:checks.length,counts:{sources:8,original_sources:5,declarations:31,moved:11,called:called.length,old_prints:26,new_core_prints:0},mathematical_predicate_calls:0,finite_proof_evaluations:0,Lean_calls:0,original_payload_acquisitions:0};
}